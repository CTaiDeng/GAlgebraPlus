"""Decide a signed ternary source by the exact fields that its assigned spins exert on the remaining names."""
import argparse
from collections import deque
from itertools import combinations
from pathlib import Path
import sys

import pnp_spin_folds as folds


def settle(adjacency, initial, preferred, pinned=()):
    """Single-site descent with one common tie preference, also on a pinned fibre."""
    spins = initial.copy()
    fixed = set(pinned)
    queue = deque(v for v in sorted(adjacency) if v not in fixed)
    active = set(queue)
    moves = 0
    while queue:
        v = queue.popleft()
        active.remove(v)
        local = sum(w * spins[u] for u, w in adjacency[v].items())
        loss = spins[v] * local
        if loss < 0 or (loss == 0 and spins[v] == preferred[v]):
            continue
        spins[v] = -spins[v]
        moves += 1
        for u in adjacency[v]:
            if u not in fixed and u not in active:
                queue.append(u)
                active.add(u)
    return spins, moves


def orders(adjacency):
    """Try the actual source order and distance layers, including cancelled interactions."""
    names = sorted(adjacency)
    seen = set()
    bfs = []
    for root in sorted(names, key=lambda v: (len(adjacency[v]), v)):
        if root in seen:
            continue
        seen.add(root)
        queue = deque([root])
        while queue:
            v = queue.popleft()
            bfs.append(v)
            for u in sorted(adjacency[v], key=lambda x: (len(adjacency[x]), x)):
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
    yield names
    if bfs != names:
        yield bfs


def energy(adjacency, spins):
    return sum(w * spins[v] * spins[u] for v, row in adjacency.items() for u, w in row.items() if v < u)


def uniform_repair(rows, spins):
    """Keep each currently satisfied triple unchanged up to joint reversal and test the induced parity laws."""
    components = folds.cuts.Parities(spins)
    bad = []
    for row in rows:
        a, b, c = (abs(t) for t in row)
        values = [spins[abs(t)] * (1 if t > 0 else -1) for t in row]
        if values[0] == values[1] == values[2]:
            bad.append((a, b, c))
        else:
            components.join(a, b, False)
            components.join(a, c, False)
    group = {v: components.locate(v)[0] for v in spins}
    flips = folds.cuts.Parities(set(group.values()))
    projected = [tuple(group[v] for v in row) for row in bad]
    while projected:
        projected, changed = folds.cuts.substitute(projected, flips)
        if projected is None or (projected and not changed):
            return None
    return {v: int((spins[v] == 1) ^ bool(flips.locate(k)[1])) for v, k in group.items()}


def local_obstruction(rows):
    """A signed crossing bound on the actual ternary rows inside a single closed neighbourhood."""
    stars = {}
    for row in rows:
        ids = tuple(abs(t) for t in row)
        for v in ids:
            stars.setdefault(v, set()).update(ids)
    checked = set()
    for v in sorted(stars):
        names = frozenset(stars[v])
        if names in checked:
            continue
        checked.add(names)
        inside = [r for r in rows if all(abs(t) in names for t in r)]
        weights = {}
        negative = 0
        for r in inside:
            for a, b in combinations(r, 2):
                edge = tuple(sorted((abs(a), abs(b))))
                opposite = (a < 0) != (b < 0)
                negative += opposite
                weights[edge] = weights.get(edge, 0) + (-1 if opposite else 1)
        limit = negative + max(0, max(weights.values(), default=0)) * (len(names) ** 2 // 4)
        if 2 * len(inside) > limit:
            return v, len(names), len(inside), limit
    return None


def minimum(adjacency, order, preferred, capacity):
    """Return the minimum energy, a closest minimizer and observed width, or defer on overflow."""
    n = len(order)
    scale = n + 1
    mass = sum(abs(w) for row in adjacency.values() for w in row.values()) // 2
    bits = max(1, (2 * mass + 1).bit_length())
    base = 1 << bits
    positions = {v: j for j, v in enumerate(order)}
    current = {0: (0, 0)}
    peak = 1
    for i, v in enumerate(order):
        column = sum(w << (bits * (positions[u] - i - 1))
                     for u, w in adjacency[v].items() if positions[u] > i)
        nxt = {}
        flag = 1 << i
        want_plus = preferred[v] == 1
        for code, (cost, word) in current.items():
            head = code % base
            if 2 * head >= base:
                head -= base
            tail = (code - head) >> bits
            step = scale * head
            for key, candidate, model in ((tail - column, cost - step + want_plus, word),
                                          (tail + column, cost + step + (not want_plus), word | flag)):
                old = nxt.get(key)
                if old is None or candidate < old[0]:
                    nxt[key] = candidate, model
                    if len(nxt) > capacity:
                        return None, None, len(nxt)
        peak = max(peak, len(nxt))
        current = nxt
    cost, word = current[0]
    return cost // scale, {v: 1 if word >> i & 1 else -1 for i, v in enumerate(order)}, peak


def solve_piece(rows, clock, trace=None):
    graph = folds.SpinGraph(rows).adj
    preferred = dict.fromkeys(graph, -1)
    candidate, moves = settle(graph, preferred, preferred)
    target = -len(rows)
    local = energy(graph, candidate)
    if trace is not None:
        trace.append(("settled", len(graph), moves, (local - target) // 4))
    if local == target:
        return True, {v: int(s == 1) for v, s in candidate.items()}
    for i, seed in enumerate((preferred, candidate)):
        if i and seed == preferred:
            continue
        word = uniform_repair(rows, seed)
        if word is not None:
            if trace is not None:
                trace.append(("joint", i))
            return True, word
    blocked = local_obstruction(rows)
    if blocked is not None:
        if trace is not None:
            trace.append(("neighbourhood", *blocked))
        return False, None
    capacity = max(64, 8 * clock)
    for order in orders(graph):
        value, word, width = minimum(graph, order, preferred, capacity)
        if trace is not None:
            trace.append(("exterior", len(order), width, value))
        if value is None:
            continue
        if value > target:
            return False, None
        if value != target:
            raise ArithmeticError("energy is below the signed ternary lower bound")
        return True, {v: int(s == 1) for v, s in word.items()}
    return None, None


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
