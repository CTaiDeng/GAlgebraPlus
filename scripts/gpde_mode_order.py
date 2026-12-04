"""Exact and bounded full-field recovery by ordered substitutions of original source modes."""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

from gpde_energy_graph import calibration, original
from gpde_energy_radius import power_center, squared
from gpde_joint_radius import contact_ball, read_problem
from gpde_observation_radius import rational
from pnp_joint_poisson import ModeDesign
from pnp_median_frame import dimacs
from pnp_observation_matching import maximum_matching


def distance_table(points):
    return [[squared(x, y) for y in points] for x in points]


def exchange_defect(i, j, obs, target):
    """Largest increases in observed distance and decreases in target distance, squared units."""
    q = t = 0
    for k in range(len(obs)):
        if k != i and k != j:
            q = max(q, obs[j][k] - obs[i][k])
            t = max(t, target[i][k] - target[j][k])
    return q, t


def chain_cover(n, allows):
    """Maximum bipartite matching in the strict order, breaking mutual ties by source index."""
    graph = [[] for _ in range(2 * n)]
    for i, j in combinations(range(n), 2):
        if allows(i, j):
            lower, upper = i, j
        elif allows(j, i):
            lower, upper = j, i
        else:
            continue
        graph[lower].append(n + upper)
        graph[n + upper].append(lower)
    matched = maximum_matching(graph)
    chains = []
    for start in range(n):
        if matched[n + start] != -1:
            continue
        chain = [start]
        while matched[chain[-1]] != -1:
            chain.append(matched[chain[-1]] - n)
        chains.append(chain)
    if sum(map(len, chains)) != n:
        raise ArithmeticError("substitution chains did not partition the original modes")
    return chains


def selections(chains, include_empty=False):
    """Suffix unions of disjoint chains in their prescribed order."""
    choices = [range(len(chain) + 1) for chain in chains]
    for cuts in product(*choices):
        ids = tuple(i for chain, cut in zip(chains, cuts) for i in chain[cut:])
        if ids or include_empty:
            yield ids


def ordered_ball(points, chains):
    """Exact minimum ball; chains supplied from closest to farthest outside each pair."""
    distinct = set()
    reduced = []
    unique = []
    for chain in chains:
        keep = []
        for i in chain:
            if points[i] not in distinct:
                distinct.add(points[i])
                unique.append(i)
                keep.append(i)
        if keep:
            reduced.append(keep)
    for ids in selections(reduced):
        ball = contact_ball([points[i] for i in ids])
        if ball is not None:
            value, centre, weights = ball
            if all(squared(points[i], centre) <= value for i in unique):
                return value, centre, tuple(ids), weights
    raise ArithmeticError("no ordered contact support covers the source set")


def source_spectrum(spec):
    rows, _, allowed = read_problem(dict(spec, epsilon=0))
    if allowed is not None:
        raise ValueError("total-energy recovery requires the full Hilbert report space")
    if not rows:
        return {"reachable": False}
    names = [row[0] for row in rows]
    observations = [row[1] for row in rows]
    targets = [row[2] for row in rows]
    n = len(names)
    obs, target = distance_table(observations), distance_table(targets)
    supplied = spec.get("chains")
    if supplied is None:
        chains = chain_cover(n, lambda i, j: exchange_defect(i, j, obs, target) == (0, 0))
        dq = dt = 0
    else:
        by_name = {name: i for i, name in enumerate(names)}
        if not isinstance(supplied, list) or any(not isinstance(c, list) or not c for c in supplied):
            raise ValueError("supplied chains must be nonempty lists of original labels")
        try:
            chains = [[by_name[name] for name in c] for c in supplied]
        except (KeyError, TypeError) as exc:
            raise ValueError("unrecognized source label in a proposed chain") from exc
        if sorted(i for c in chains for i in c) != list(range(n)):
            raise ValueError("supplied chains must partition the original modes")
        dq = dt = 0
        for chain in chains:
            for i, j in combinations(chain, 2):
                q, t = exchange_defect(i, j, obs, target)
                dq, dt = max(dq, q), max(dt, t)
    count = prod(len(c) + 1 for c in chains) - 1
    budget = spec.get("selection_budget", (n + 1)**2)
    energy = rational(spec["noise_squared"]) if "noise_squared" in spec else None
    if energy is not None and energy < 0:
        raise ValueError("negative total energy")
    if type(budget) is not int or budget < 0:
        raise ValueError("selection budget must be a nonnegative integer")
    out = dict(reachable=True, chains=[[names[i] for i in c] for c in chains],
               number_of_selections=count, observation_defect=str(dq), target_defect=str(dt))
    if count > budget:
        return dict(out, computed=False)
    front = {}
    for ids in selections(chains):
        selected = set(ids)
        used = [[i for i in chain if i in selected] for chain in chains]
        def ball_of(points, towards_far, defect):
            if not defect:
                return ordered_ball(points, towards_far)
            # An inexact ordering can lose an active contact. Use unrestricted contacts here.
            centre, value, local, weights = power_center([points[i] for i in ids], [0]*len(ids))
            return value, centre, tuple(ids[i] for i in local), weights
        cost, report, _, _ = ball_of(observations, [c[::-1] for c in used], dq)
        loss, centre, contacts, weights = ball_of(targets, used, dt)
        if cost not in front or loss > front[cost][0]:
            front[cost] = (loss, report, centre, contacts, weights, ids)
    knots = []
    best = -1
    for cost in sorted(front):
        loss = front[cost][0]
        if loss > best:
            knots.append(cost)
            best = loss
    qshift, tshift = Fraction(n-1, n)*dq, Fraction(n-1, n)*dt
    out.update(computed=True, exact_spectrum=not (dq or dt),
               observation_squared_slack=str(qshift), target_squared_slack=str(tshift),
               suffix_spectrum=[[str(x), str(front[x][0])] for x in knots])
    if energy is not None:
        key = max(x for x in knots if x <= energy)
        loss, report, centre, contacts, weights, ids = front[key]
        hi = front[max(x for x in knots if x <= energy + qshift)][0] + tshift
        hi = min(hi, front[knots[-1]][0])  # the full library is itself a suffix union
        out.update(exact=loss == hi, squared_range=[str(loss),str(hi)],
                   witness_report=list(map(str, report)), witness_modes=[names[i] for i in ids],
                   target_center=list(map(str, centre)), target_contacts=[names[i] for i in contacts],
                   target_weights=list(map(str, weights)))
    return out


def reduce_rows(raw):
    """Project pure original literals; for opposite pairs retain every common shorter consequence."""
    rows = {frozenset(c) for c in raw if not any(-x in c for x in c)}
    chosen = set()
    pairs = passes = 0
    while rows and frozenset() not in rows:
        passes += 1
        consequences = set()
        for row in rows:
            for lit in row:
                if lit > 0:
                    base = row - {lit}
                    if base | {-lit} in rows:
                        consequences.add(base)
        pairs += len(consequences - rows)
        all_rows = rows | consequences
        essential = {row for row in all_rows if not any(
            frozenset(sub) in all_rows for size in range(len(row)) for sub in combinations(row, size))}
        support = {l for c in essential for l in c}
        pure = {l for l in support if -l not in support}
        chosen.update(pure)
        nxt = {row for row in essential if row.isdisjoint(pure)}
        if nxt == rows:
            break
        rows = nxt
    if frozenset() in rows:
        return [()], chosen, pairs, passes
    order = lambda c: (len(c), c)
    return sorted((tuple(sorted(c)) for c in rows), key=order), chosen, pairs, passes


def source_threshold(raw, row_budget=None, word_budget=None):
    prior = original(raw, row_budget, word_budget)
    if prior["exact"]:
        return dict(prior, inherited=True)
    core, chosen, pairs, passes = reduce_rows(raw)
    cap = (1 + sum(1 + len(c) for c in raw)) ** 2
    right = original(core, cap if row_budget is None else row_budget,
                     cap if word_budget is None else word_budget)
    answer = right["satisfiable"]
    out = dict(prior, inherited=False, projected_rows=len(core), shorter_consequences=pairs,
               pure_choices=sorted(chosen), passes=passes, projected_table_spent=right["table_spent"],
               projected_words_tried=right["words_tried"])
    if answer is None:
        return out
    model = (set(right.get("source_ones", [])) | {v for v in chosen if v>0}) - {-v for v in chosen if v<0}
    if answer and not all(any((abs(l) in model) == (l>0) for l in row) for row in raw):
        raise ArithmeticError("projected model failed an original clause")
    design = ModeDesign(raw)
    m = design.m
    good, bad, beta = calibration(design.size, m)
    loss = Fraction(m-1, m) if answer else Fraction(m-2, m-1)
    cost = good if answer else bad
    modes = design.clique(model, answer)
    out.update(exact=True, satisfiable=answer, squared_range=[str(loss),str(loss)],
               critical_raw_energy_squared=str(cost), critical_unit_energy_squared=str(cost/beta**2),
               witness_modes=modes)
    if answer:
        out["source_ones"] = sorted(model)
    return out


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--dimacs", action="store_true", help="compute the calibrated threshold from original clauses")
    args = parser.parse_args()
    if args.dimacs:
        result = source_threshold(dimacs(args.source))
    else:
        result = source_spectrum(json.loads(args.source.read_text(encoding="utf8"), parse_float=Decimal))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
