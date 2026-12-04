"""Decide signed NAE roots by testing exactly when two spins can share one optimal value."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

import pnp_balanced_cuts as cuts


def min_fields(columns):
    """For each attainable first field store the smallest simultaneous second field."""
    free = sum(abs(b) for a, b in columns if not a)
    table = {0: -free}
    for a, b in columns:
        if not a:
            continue
        nxt = {}
        for field, low in table.items():
            for x, y in ((field + a, low + b), (field - a, low - b)):
                if x not in nxt or y < nxt[x]:
                    nxt[x] = y
        table = nxt
    return table


def fibre_relations(coupling, columns):
    """Return all signs that retain a minimum for every exterior spin word."""
    first = sum(abs(a) for a, b in columns if not b)
    second = sum(abs(b) for a, b in columns if not a)
    if first > abs(coupling) and second > abs(coupling):
        # Opposite exterior choices cancel two parallel columns of equal magnitude.
        odd = set()
        for a, b in columns:
            if a and b:
                col = (a, b) if a > 0 else (-a, -b)
                if col in odd:
                    odd.remove(col)
                else:
                    odd.add(col)
        shared_a = sum(a for a, b in odd)
        shared_b = sum(b for a, b in odd)
        if first > abs(coupling) + abs(shared_a) and second > abs(coupling) + abs(shared_b):
            return ()
    table = min_fields(columns)
    valid = []
    for sign in (1, -1):
        for a in table:
            if a < 0:
                continue
            # Negating all exterior spins maps the row at a to the row at -a.
            b = table[sign * a]
            if abs(a + b) - abs(a - b) < 2 * sign * coupling:
                break
        else:
            valid.append(sign)
    return tuple(valid)


class SpinGraph:
    def __init__(self, rows):
        names = {abs(t) for row in rows for t in row}
        self.adj = {v: {} for v in names}
        self.size = dict.fromkeys(names, 1)
        self.parity = cuts.Parities(names)
        self.constant = 0
        for row in rows:
            for a, b in combinations(row, 2):
                self.add(abs(a), abs(b), 1 if (a > 0) == (b > 0) else -1)

    def add(self, u, v, delta):
        w = self.adj[u].get(v, 0) + delta
        if w:
            self.adj[u][v] = self.adj[v][u] = w
        else:
            self.adj[u].pop(v, None)
            self.adj[v].pop(u, None)

    def fold(self, u, v, sign):
        neighbours = self.adj.pop(v)
        self.constant += sign * neighbours.pop(u, 0)
        self.adj[u].pop(v, None)
        for w, price in neighbours.items():
            del self.adj[w][v]
            self.add(u, w, sign * price)
        self.size[u] += self.size.pop(v)
        self.parity.join(u, v, sign < 0)

    def proportional(self):
        """Proportional full rows have no edge inside their class."""
        seen, folds = {}, []
        for v, row in sorted(self.adj.items()):
            items = sorted(row.items())
            divisor = 0
            for _, value in items:
                divisor = gcd(divisor, value)
            direction = -1 if items and items[0][1] < 0 else 1
            key = tuple((w, direction * value // divisor) for w, value in items)
            if key in seen:
                u, old = seen[key]
                folds.append((u, v, old * direction))
            else:
                seen[key] = v, direction
        return folds

    def relation(self, u, v):
        left, right = self.adj[u], self.adj[v]
        outside = (left.keys() | right.keys()) - {u, v}
        columns = [(left.get(w, 0), right.get(w, 0)) for w in outside]
        return fibre_relations(left.get(v, 0), columns)

    def find_pair(self, expanded):
        names = sorted(self.adj, key=lambda v: (-self.size[v], v))
        for u, v in combinations(names, 2):
            preferred = self.size[u] > 1 and v not in self.adj[u]
            if preferred != expanded:
                continue
            signs = self.relation(u, v)
            if signs:
                return u, v, signs[0]
        return None

    def mapped(self, rows):
        read = {}
        for v in self.parity.parent:
            root, flip = self.parity.locate(v)
            read[v] = -root if flip else root
        result = set()
        for row in rows:
            terms = {read[abs(t)] if t > 0 else -read[-t] for t in row}
            if any(-t in terms for t in terms):
                continue
            positive = tuple(sorted(terms, key=abs))
            result.add(positive)
            result.add(tuple(-t for t in positive))
        return list(result)

    def model(self, assignment):
        result = {}
        for v in self.parity.parent:
            root, flip = self.parity.locate(v)
            result[v] = assignment.get(root, 0) ^ flip
        return result

    def small_decision(self, target):
        names = sorted(self.adj)
        ix = {v: i for i, v in enumerate(names)}
        edges = [(ix[u], ix[v], c) for u in names for v, c in self.adj[u].items() if u < v]
        # Global complementation gives the same energy. Fix the highest bit to zero.
        for word in range(1 << max(0, len(names) - 1)):
            energy = self.constant + sum(-c if (word >> i ^ word >> j) & 1 else c for i, j, c in edges)
            if energy == target:
                return True, {v: word >> j & 1 for v, j in ix.items()}
        return False, None


def solve_piece(rows, clock, trace):
    graph = SpinGraph(rows)
    changed = False
    while True:
        bunch = graph.proportional()
        if bunch:
            for pair in bunch:
                graph.fold(*pair)
            if trace is not None:
                trace.append(("proportional", bunch))
            changed = True
            continue
        pair = graph.find_pair(True)
        if pair is None:
            if (1 << max(0, len(graph.adj) - 1)) <= clock:
                answer, word = graph.small_decision(-len(rows))
            elif changed:
                answer, word = cuts.solve(graph.mapped(rows))
            else:
                answer, word = cuts.solve_component(rows)
            if answer is not None:
                if trace is not None:
                    trace.append(("terminal", len(graph.adj), answer))
                return answer, graph.model(word) if word is not None else None
            pair = graph.find_pair(False)
        if pair is None:
            if changed:
                return cuts.solve_component(rows)
            return None, None
        graph.fold(*pair)
        if trace is not None:
            trace.append(("fields", pair))
        changed = True


def solve_with(raw, piece_solver, trace=None):
    rows, parity, reference = cuts.signed_source(raw)
    clock = 2 + sum(map(len, raw))
    while True:
        rows, changed = cuts.substitute(rows, parity)
        if rows is None:
            return False, None
        if not changed:
            break
    model, pending = {}, False
    for piece in cuts.components(rows):
        answer, word = piece_solver(piece, clock, trace)
        if answer is False:
            return False, None
        if answer is None:
            pending = True
        else:
            model.update(word)
    if pending:
        return None, None

    def value(v):
        root, offset = parity.locate(v)
        return model.get(root, 0) ^ offset

    flip = value(reference) if reference is not None else 0
    original = {abs(t): value(abs(t)) ^ flip for row in raw for t in row}
    if not all(any(original[abs(t)] == (t > 0) for t in row) for row in raw):
        raise ArithmeticError("a folded model failed the original clauses")
    return True, original


def solve(raw, trace=None):
    return solve_with(raw, solve_piece, trace)


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    answer, _ = solve(cuts.dimacs(parser.parse_args().source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
