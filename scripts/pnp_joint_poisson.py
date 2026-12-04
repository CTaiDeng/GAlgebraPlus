"""Recover the minimax error of a Dirichlet-Poisson source library from a raw 3-CNF."""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

from pnp_median_frame import dimacs


class ModeDesign:
    """Mode indices are zero-based here; physical frequencies are index plus one."""

    def __init__(self, raw):
        if any(len(c) > 3 or any(type(l) is not int or l == 0 for l in c) for c in raw):
            raise ValueError(
                "expected nonzero signed literals in clauses of width at most three"
            )
        self.raw = raw
        self.m = 1 << (len(raw) + 2).bit_length()
        self.last_name = max((abs(l) for c in raw for l in c), default=0)
        self.clauses = [
            *raw,
            *((self.last_name + j + 1,) for j in range(self.m - len(raw))),
        ]
        self.occ = [(j, l) for j, clause in enumerate(self.clauses) for l in clause]
        self.size = 4 * self.m - 1

    def fallback_part(self, i):
        return min(i - len(self.occ), self.m - 2)

    def adjacent(self, i, j):
        if not (0 <= i < self.size and 0 <= j < self.size):
            raise ValueError("mode outside this library")
        if i > j:
            i, j = j, i
        if j < len(self.occ):
            a, s = self.occ[i]
            b, t = self.occ[j]
            return a != b and s != -t
        return i >= len(self.occ) and self.fallback_part(i) != self.fallback_part(j)

    def probe(self, i, j, state):
        if not (0 <= i < j < self.size and 0 <= state < self.size):
            raise ValueError("specify an ordered probe pair and a valid mode index")
        return 0 if self.adjacent(i, j) else int(state == j) - int(state == i)

    def clique(self, ones, sat):
        if not sat:
            return list(range(len(self.occ), len(self.occ) + self.m - 1))
        by_clause = {}
        for i, (j, lit) in enumerate(self.occ):
            val = abs(lit) > self.last_name or abs(lit) in ones
            if val == (lit > 0):
                by_clause.setdefault(j, i)
        if len(by_clause) != self.m:
            raise ValueError("the proposed raw word does not satisfy every clause")
        return list(by_clause.values())


def max_satisfied(raw, budget):
    """Max-sum elimination on original factor tables; return a maximizing raw word."""
    if type(budget) is not int or budget < 0:
        raise ValueError("row-evaluation budget must be a nonnegative integer")
    factors = []
    graph = {}
    used = peak = 0
    for clause in raw:
        names = tuple(sorted({abs(l) for l in clause}))
        cost = (1 << len(names)) * max(1, len(clause))
        if used + cost > budget:
            return None, None, used, peak
        used += cost
        loc = [(names.index(abs(l)), l > 0) for l in clause]
        table = [
            int(any(bool(i & (1 << j)) == bit for j, bit in loc))
            for i in range(1 << len(names))
        ]
        factors.append((names, table))
        for v in names:
            graph.setdefault(v, set()).update(set(names) - {v})
    steps = []
    while graph:
        # Minimum current degree needs no separator advice; ties use the original name.
        v = min(graph, key=lambda x: (len(graph[x]), x))
        ns = tuple(sorted(graph[v]))
        peak = max(peak, len(ns))
        active, rest = [], []
        for f in factors:
            (active if v in f[0] else rest).append(f)
        # Charge both assignments and the reading of all indices of every incident factor.
        cost = (2 << len(ns)) * sum(max(1, len(s)) for s, _ in active)
        if used + cost > budget:
            return None, None, used, peak
        used += cost
        layout = {name: j for j, name in enumerate((v, *ns))}
        tables = [([layout[x] for x in s], vals) for s, vals in active]
        values, choices = [], []
        for bits in range(1 << len(ns)):
            scores = []
            for low in (0, 1):
                mask = 2 * bits + low
                score = 0
                for positions, vals in tables:
                    idx = sum(
                        ((mask >> pos) & 1) << j for j, pos in enumerate(positions)
                    )
                    score += vals[idx]
                scores.append(score)
            choices.append(scores[1] > scores[0])
            values.append(max(scores))
        steps.append((v, ns, choices))
        factors = [*rest, (ns, values)]
        del graph[v]
        for j in ns:
            graph[j].discard(v)
            graph[j].update(ns)
            graph[j].discard(j)
    optimum = sum(vals[0] for _, vals in factors)
    ones = set()
    for v, ns, choices in reversed(steps):
        index = sum((x in ones) << j for j, x in enumerate(ns))
        if choices[index]:
            ones.add(v)
    actual = sum(any((abs(l) in ones) == (l > 0) for l in c) for c in raw)
    if actual != optimum:
        raise ArithmeticError("elimination and raw objective disagree")
    return optimum, ones, used, peak


def solve(raw, budget=None):
    design = ModeDesign(raw)
    if budget is None:
        budget = (1 + sum(1 + len(c) for c in raw)) ** 2
    maximum, ones, used, peak = max_satisfied(raw, budget)
    m = design.m
    low, high = Fraction(m - 2, m - 1), Fraction(m - 1, m)
    result = dict(
        clauses=len(raw),
        layers=m,
        modes=design.size,
        probes=design.size * (design.size - 1) // 2,
        scalar_radius="1/2",
        lower_squared=str(low),
        upper_squared=str(high),
        exact=False,
        budget=budget,
        spent=used,
        max_separator=peak,
    )
    if maximum is not None:
        sat = maximum == len(raw)
        value = str(high if sat else low)
        result.update(
            exact=True,
            lower_squared=value,
            upper_squared=value,
            max_satisfied_original=maximum,
            maximizing_ones=sorted(ones),
            clique_modes=design.clique(ones, sat),
            satisfiable=sat,
        )
    return result


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument(
        "--budget",
        type=int,
        help="factor-entry budget (default: quadratic in raw size)",
    )
    args = parser.parse_args()
    print(json.dumps(solve(dimacs(args.source), args.budget), indent=2))


if __name__ == "__main__":
    main()
