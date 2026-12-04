"""Read signed NAE through groups of variables whose coordinatewise majority preserves each row."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

import pnp_spin_folds as folds
from pnp_median_frame import echelon


def partitions(rows):
    """Group by the number of common non-neighbours. Test every distinct partition produced."""
    names = sorted({abs(t) for row in rows for t in row})
    n = len(names)
    pos = {v: i for i, v in enumerate(names)}
    missing = [(1 << n) - 1 for _ in names]
    for row in rows:
        for u, v in combinations((pos[abs(t)] for t in row), 2):
            missing[u] &= ~(1 << v)
            missing[v] &= ~(1 << u)
    levels = defaultdict(list)
    for i, j in combinations(range(n), 2):
        levels[(missing[i] & missing[j]).bit_count()].append((i, j))
    union = folds.cuts.Parities(range(n))
    count = n
    for score in sorted(levels, reverse=True):
        prior = count
        for i, j in levels[score]:
            if union.locate(i)[0] != union.locate(j)[0]:
                union.join(i, j, 0)
                count -= 1
        if count < 3:
            return
        if prior != count:
            bins = defaultdict(list)
            for i, name in enumerate(names):
                bins[union.locate(i)[0]].append(name)
            yield list(bins.values())


def chart(rows, groups):
    """Certify common signs and enough actual row incidences in every occupied group triple."""
    owner = {v: i for i, group in enumerate(groups) for v in group}
    cells = defaultdict(list)
    for row in rows:
        ordered = tuple(sorted(row, key=lambda t: owner[abs(t)]))
        key = tuple(owner[abs(t)] for t in ordered)
        if len(set(key)) != 3:
            return None
        cells[key].append(ordered)
    bounds = []
    for key, local in cells.items():
        cap = 0
        for i, j in ((0, 1), (0, 2), (1, 2)):
            freq = Counter((abs(row[i]), abs(row[j])) for row in local)
            cap += max(freq.values()) * (len(groups[key[i]]) * len(groups[key[j]]) // 2)
        if 2 * len(local) <= cap:
            return None
        bounds.append((len(local), cap))

    names = sorted(owner)
    index = {v: i for i, v in enumerate(names)}
    base = sorted(cells)
    def equations():
        for k, key in enumerate(base):
            offset = len(names) + 2 * k
            for row in cells[key]:
                a, b, c = row
                start = 1 << index[abs(a)]
                yield start ^ (1 << index[abs(b)]) ^ (1 << offset), (a < 0) ^ (b < 0)
                yield start ^ (1 << index[abs(c)]) ^ (1 << (offset + 1)), (a < 0) ^ (c < 0)
    pivots, ok = echelon(equations())
    if not ok:
        return None
    solution = 0
    for pivot, (mask, rhs) in sorted(pivots.items()):
        if ((mask & solution).bit_count() & 1) ^ rhs:
            solution |= 1 << pivot
    switches = {v: solution >> i & 1 for v, i in index.items()}
    quotient = []
    for k, (a, b, c) in enumerate(base):
        offset = len(names) + 2 * k
        quotient.append((a + 1, -(b + 1) if solution >> offset & 1 else b + 1,
                         -(c + 1) if solution >> (offset + 1) & 1 else c + 1))
    return quotient, owner, switches, bounds


def solve_piece(rows, clock, trace):
    for groups in partitions(rows):
        cert = chart(rows, groups)
        if cert is None:
            continue
        quotient, owner, switches, bounds = cert
        answer, word = folds.solve_piece(quotient, clock, None)
        if trace is not None:
            trace.append(("majority", len(owner), len(groups), len(quotient),
                          min(2 * size - cap for size, cap in bounds), answer))
        if answer is False:
            return False, None
        if answer is True:
            return True, {v: word[group + 1] ^ switches[v] for v, group in owner.items()}
    return folds.solve_piece(rows, clock, trace)


def solve(raw, trace=None):
    return folds.solve_with(raw, solve_piece, trace)


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    answer, _ = solve(folds.cuts.dimacs(parser.parse_args().source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
