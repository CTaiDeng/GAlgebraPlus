"""Minimum total observation energy for simultaneously plausible Dirichlet source modes."""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from gpde_energy_radius import linear
from gpde_observation_radius import rational
from pnp_joint_poisson import ModeDesign, max_satisfied
from pnp_median_frame import dimacs, two_sat


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(graph, mask, complement=False):
    rest = mask
    groups = []
    while rest:
        frontier = rest & -rest
        rest ^= frontier
        group = frontier
        while frontier:
            nxt = 0
            for i in members(frontier):
                nxt |= ~graph[i] if complement else graph[i]
            frontier = nxt & rest
            rest ^= frontier
            group |= frontier
        groups.append(group)
    return groups


def mass(graph, mask):
    """Minimum squared norm of a convex combination, in the original Gram matrix."""
    ids = list(members(mask))
    diagonal = len(graph) + 1
    gram = [[diagonal if i == j else ((graph[i] >> j) & 1) for j in ids] for i in ids]
    v = linear(gram, [1] * len(ids))
    total = sum(v)
    weights = [x / total for x in v]
    if min(weights) <= 0:
        raise ArithmeticError("equal-energy source contact weights must be positive")
    return 1 / total, weights


def probe_pair(n, adjacent, pair, divisor=1):
    """Return exact sparse cosine coefficients; physical frequency is mode index plus one."""
    i, j = pair
    if not (type(i) is int and type(j) is int and 0 <= i < j < n):
        raise ValueError(
            "probe pair must use distinct ascending zero-based mode indices"
        )
    first = {str(i + 1): str(Q(i + 1) / divisor)}
    second = {}
    dest = first if adjacent(i, j) else second
    dest[str(j + 1)] = str(Q(j + 1) / divisor)
    return dict(
        pair=[i, j],
        cosine_coefficients=[first, second],
        private_cosine_coefficients={str(i + 1): str(Q(i + 1) / divisor)},
        private_copies=2,
    )


def graph_profile(spec, pair=None):
    n = spec["modes"]
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive mode count")
    graph = [0] * n
    for i, j in spec["edges"]:
        if (
            type(i) is not int
            or type(j) is not int
            or not (0 <= i < n and 0 <= j < n)
            or i == j
        ):
            raise ValueError("invalid pair of mode indices")
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    if pair is not None:
        return probe_pair(n, lambda i, j: (graph[i] >> j) & 1, pair)
    budget = spec.get("subset_budget", (n + 1) ** 2)
    if type(budget) is not int or budget < 0:
        raise ValueError("subset budget must be a nonnegative integer")
    b = rational(spec["noise_squared"]) if "noise_squared" in spec else None
    if b is not None and b < 0:
        raise ValueError("negative noise budget")
    full = (1 << n) - 1
    tasks, splits, tables = [(full, False)], {}, {}
    spent = merges = 0
    while tasks:
        mask, finish = tasks.pop()
        count = mask.bit_count()
        if finish:
            left, right, cross = splits.pop(mask)
            x, y = tables.pop(left), tables.pop(right)
            best = dict(x)
            for r, (value, ids) in y.items():
                if r not in best or value > best[r][0]:
                    best[r] = value, ids
            for a, (p, u) in x.items():
                for bsize, (q, v) in y.items():
                    merged = cross + (p - cross) * (q - cross) / (p + q - 2 * cross)
                    r = a + bsize
                    if r not in best or merged > best[r][0]:
                        best[r] = merged, u | v
            tables[mask] = best
            merges += 1
            continue
        if count == 1:
            tables[mask] = {1: (Q(n + 1), mask)}
            continue
        for cross in (0, 1):
            groups = components(graph, mask, bool(cross))
            if len(groups) > 1:
                left = 0
                for g in groups:
                    if left.bit_count() >= count // 2:
                        break
                    left |= g
                if left == mask:
                    left ^= groups[-1]
                right = mask ^ left
                splits[mask] = (left, right, cross)
                tasks.extend(((mask, True), (right, False), (left, False)))
                break
        else:
            charge = (1 << count) - 1
            if spent + charge > budget:
                return dict(
                    exact=False,
                    unresolved_modes=list(members(mask)),
                    subset_spent=spent,
                )
            spent += charge
            table = {}
            subset = mask
            while subset:
                r = subset.bit_count()
                v, _ = mass(graph, subset)
                if r not in table or v > table[r][0]:
                    table[r] = v, subset
                subset = (subset - 1) & mask
            tables[mask] = table
    table = tables[full]
    energies = [n + 1 - table[r][0] for r in range(1, n + 1)]
    out = dict(
        exact=True,
        minimum_energy_by_size=list(map(str, energies)),
        subset_spent=spent,
        merges=merges,
    )
    if b is not None:
        r = max(i for i, e in enumerate(energies, 1) if e <= b)
        out.update(
            worst_squared=str(1 - Q(1, r)), witness_modes=list(members(table[r][1]))
        )
    return out


def calibration(n, r):
    if not 2 <= r <= n or n < 4:
        raise ValueError(
            "energy calibration needs at least four modes and an order from 2 to n"
        )
    a = n
    good = Q(a * (r - 1), r)
    gap = Q(2 * a, r * (r * (a - 1) + 2))
    mid = good + gap / 2
    grid = 16 * n * r * r
    beta = Q(isqrt(grid**2 * mid.numerator // mid.denominator), grid)
    if not good < beta**2 < good + gap:
        raise ArithmeticError("physical calibration missed the separation interval")
    return good, good + gap, beta


def clause_components(raw):
    """Use original variable names and preserve the order and signs inside each component."""
    incident = {}
    for i, c in enumerate(raw):
        for l in c:
            incident.setdefault(abs(l), []).append(i)
    used = set()
    for i, clause in enumerate(raw):
        if i in used:
            continue
        used.add(i)
        bag = [i]
        for j in bag:
            for l in raw[j]:
                for t in incident.pop(abs(l), []):
                    if t not in used:
                        used.add(t)
                        bag.append(t)
        yield [raw[j] for j in sorted(bag)]


def binary_section(raw, budget):
    rows = []
    covered = set()
    for c in raw:
        row = tuple(dict.fromkeys(c))
        if any(-l in row for l in row):
            continue
        rows.append(row)
        names = {abs(l) for l in row}
        if len(names) == 3 and names.isdisjoint(covered):
            covered.update(names)
    tries = 1 << len(covered)
    if tries > budget:
        return None, None, 0
    names = sorted(covered)
    for mask in range(tries):
        fixed = {v: bool((mask >> j) & 1) for j, v in enumerate(names)}
        rem = [
            tuple(l for l in row if abs(l) not in fixed)
            for row in rows
            if not any(abs(l) in fixed and fixed[abs(l)] == (l > 0) for l in row)
        ]
        model = two_sat(rem)
        if model is not None:
            ones = {v for v, bit in (fixed | model).items() if bit}
            return True, ones, mask + 1
    return False, None, tries


def original(raw, row_budget=None, word_budget=None):
    design = ModeDesign(raw)
    m, n = design.m, design.size
    cap = (1 + sum(1 + len(c) for c in raw)) ** 2
    row_budget = cap if row_budget is None else row_budget
    word_budget = cap if word_budget is None else word_budget
    if any(type(b) is not int or b < 0 for b in (row_budget, word_budget)):
        raise ValueError("expected nonnegative integer budgets")
    good, bad, beta = calibration(n, m)
    out = dict(
        layers=m,
        modes=n,
        probe_slots=n * (n - 1) + 2 * n,
        raw_window=[str(good), str(bad)],
        probe_divisor=str(beta),
        unit_window_squared=[str(good / beta**2), str(bad / beta**2)],
        safe_radius_perturbation=str(Q(1, 16 * m**3)),
        stability_squared=str(beta**2 / n),
        unit_gain_noise=str(beta / n**2),
        original_box_probes_total_energy_quarter="0",
    )
    used = tried = 0
    ones = set()
    undecided = False
    answer = True
    details = []
    for block in clause_components(raw):
        # A cheaply covered ternary part can be decided directly on binary sections.
        val, word, count = binary_section(block, word_budget - tried)
        tried += count
        method = "binary sections"
        if val is None:
            best, word, cost, width = max_satisfied(block, row_budget - used)
            used += cost
            val = None if best is None else best == len(block)
            method = "original factor tables"
        details.append(dict(clauses=len(block), answer=val, method=method))
        if val is False:
            answer = False
            break
        if val is None:
            undecided = True
        else:
            ones.update(word)
    if answer and undecided:
        answer = None
    out.update(
        exact=answer is not None,
        satisfiable=answer,
        table_spent=used,
        words_tried=tried,
        components=details,
    )
    lo, hi = Q(m - 2, m - 1), Q(m - 1, m)
    out["squared_range"] = [
        str(hi if answer is True else lo),
        str(lo if answer is False else hi),
    ]
    if answer is not None:
        if answer and not all(any((abs(l) in ones) == (l > 0) for l in c) for c in raw):
            raise ArithmeticError("the assembled word failed the original formula")
        out["witness_modes"] = design.clique(ones, answer)
        critical = good if answer else bad
        out["critical_raw_energy_squared"] = str(critical)
        out["critical_unit_energy_squared"] = str(critical / beta**2)
        if answer:
            out["source_ones"] = sorted(ones)
            out["critical_contact"] = dict(
                ordinary_weight=str(Q(1, m)), exceptional_modes=[]
            )
        else:
            # The last fallback part has at least two vertices. This extra mode
            # adds exactly one missing edge to the displayed (m-1)-mode clique.
            out["critical_add_mode"] = len(design.occ) + m - 1
            den = m * (n - 1) + 2
            out["critical_contact"] = dict(
                ordinary_weight=str(Q(n - 1, den)),
                exceptional_modes=[out["witness_modes"][-1], out["critical_add_mode"]],
                exceptional_weight=str(Q(n, den)),
            )
    return out


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument(
        "--dimacs",
        action="store_true",
        help="construct the calibrated Poisson experiment from raw clauses",
    )
    p.add_argument(
        "--pair",
        type=int,
        nargs=2,
        metavar=("I", "J"),
        help="read one physical probe pair without solving the threshold problem",
    )
    args = p.parse_args()
    if args.dimacs:
        raw = dimacs(args.source)
        if args.pair is None:
            out = original(raw)
        else:
            design = ModeDesign(raw)
            _, _, beta = calibration(design.size, design.m)
            out = probe_pair(design.size, design.adjacent, args.pair, beta)
    else:
        out = graph_profile(
            json.loads(args.source.read_text(encoding="utf8"), parse_float=Decimal),
            args.pair,
        )
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
