"""Solve signed not-all-equal components by exact quadratic bounds and binary projections."""
import argparse
import sys
from itertools import combinations, product
from pathlib import Path

from pnp_median_frame import basis, chart, dimacs, lift, normalize, read, span, two_sat


class Parities:
    """A stored offset is the XOR of the bit at a vertex and the bit at its parent."""
    def __init__(self, names):
        self.parent = {v: v for v in names}
        self.offset = {v: 0 for v in names}

    def locate(self, v):
        path = []
        while self.parent[v] != v:
            path.append(v)
            v = self.parent[v]
        bit = 0
        for child in reversed(path):
            bit ^= self.offset[child]
            self.parent[child] = v
            self.offset[child] = bit
        return v, bit

    def join(self, a, b, different):
        u, x = self.locate(a)
        v, y = self.locate(b)
        rhs = x ^ y ^ different
        if u == v:
            return rhs == 0
        self.parent[v] = u
        self.offset[v] = rhs
        return True


def packets(raw):
    tables = {}
    for clause in raw:
        if len(clause) > 3 or 0 in clause:
            raise ValueError("expected nonzero signed literals and at most three per clause")
        if any(-t in clause for t in clause):
            continue
        scope = tuple(sorted({abs(t) for t in clause}))
        word = sum(1 << i for i, v in enumerate(scope) if -v in clause)
        tables.setdefault(scope, set()).add(word)
    constraints = []
    for scope, bad in tables.items():
        mask = (1 << len(scope)) - 1
        if len(bad) == mask+1:
            return [()]
        if any((w ^ mask) not in bad for w in bad):
            return None
        for w in sorted(bad):
            if w < (w ^ mask):
                constraints.append(tuple(-v if w >> i & 1 else v for i, v in enumerate(scope)))
    return constraints


def substitute(edges, parities):
    kept = []
    changed = False
    for edge in edges:
        row = set()
        for t in edge:
            root, offset = parities.locate(abs(t))
            row.add(-root if offset ^ (t < 0) else root)
        if any(-t in row for t in row):
            continue
        if len(row) <= 1:
            return None, False
        if len(row) == 2:
            a, b = row
            if not parities.join(abs(a), abs(b), 1 ^ (a < 0) ^ (b < 0)):
                return None, False
            changed = True
        else:
            ordered = tuple(sorted(row, key=abs))
            kept.append(ordered if ordered[0] > 0 else tuple(-a for a in ordered))
    return list(dict.fromkeys(kept)), changed


def components(edges):
    links = Parities({abs(t) for row in edges for t in row})
    for a, b, c in edges:
        links.join(abs(a), abs(b), 0)
        links.join(abs(a), abs(c), 0)
    parts = {}
    for row in edges:
        parts.setdefault(links.locate(abs(row[0]))[0], []).append(row)
    return parts.values()


def binary_component(edges, names):
    coords = {v: 1 << i for i, v in enumerate(names)}
    groups = {}
    for a, b, c in edges:
        p = coords[abs(a)] ^ coords[abs(b)]
        q = coords[abs(a)] ^ coords[abs(c)]
        space = span((p,q))
        word = lift([(p,(a<0) ^ (b<0)), (q,(a<0) ^ (c<0))])
        groups.setdefault(space, set()).add(read(word, basis(space)))
    proposal = chart(normalize(groups))
    if proposal is None:
        return None, {}
    axes, rows = proposal
    model = two_sat(rows)
    if model is None:
        return False, {}
    word = lift((v,model.get(v,0)) for v in axes)
    return True, {v: (word >> i) & 1 for i, v in enumerate(names)}


def add_row(matrix, columns, row):
    """Accumulate three times the signed incidence Gram matrix minus the degree diagonal."""
    for a in row:
        i = columns[abs(a)]
        matrix[i][i] -= 1
        for b in row:
            j = columns[abs(b)]
            matrix[i][j] += 3 if (a>0) == (b>0) else -3


def positive_definite(matrix):
    """The pivots of symmetric fraction-free elimination are the leading principal minors."""
    a = [row[:] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                numerator = pivot*a[i][j] - a[i][k]*a[k][j]
                value, rem = divmod(numerator, previous)
                if rem:
                    raise ArithmeticError("inexact fraction-free elimination")
                a[i][j] = a[j][i] = value
        previous = pivot
    return bool(a)


def two_kernel_directions(edges, columns):
    """Two real null directions survive any single added row on the current vertices."""
    width = len(columns)
    if width > len(edges) + 1:
        return True
    rows = [[0] * width for _ in edges]
    for values, edge in zip(rows, edges):
        for literal in edge:
            values[columns[abs(literal)]] = 1 if literal > 0 else -1
    rank = 0
    previous = 1
    for col in range(width):
        pivot_row = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot_row is None:
            continue
        rows[rank], rows[pivot_row] = rows[pivot_row], rows[rank]
        pivot = rows[rank][col]
        for i in range(rank + 1, len(rows)):
            multiplier = rows[i][col]
            for j in range(col + 1, width):
                value, remainder = divmod(pivot * rows[i][j] - multiplier * rows[rank][j], previous)
                if remainder:
                    raise ArithmeticError("inexact rectangular elimination")
                rows[i][j] = value
        previous = pivot
        rank += 1
        if rank >= width - 1:
            return False
    return True


def inspect(edges):
    names = sorted({abs(t) for row in edges for t in row})
    binary, assignment = binary_component(edges, names)
    if binary is not None:
        return binary, assignment, None
    cols = {v: i for i, v in enumerate(names)}
    if two_kernel_directions(edges, cols):
        return None, {}, None
    matrix = [[0]*len(names) for _ in names]
    pairs = set()
    for row in edges:
        add_row(matrix, cols, row)
        pairs.update(combinations(sorted(abs(t) for t in row), 2))
    if positive_definite(matrix):
        return False, {}, None
    for triple in combinations(names, 3):
        if any(pair in pairs for pair in combinations(triple, 2)):
            continue
        a, b, c = triple
        for sb, sc in product((-1,1), repeat=2):
            candidate = (a,sb*b,sc*c)
            augmented = [row[:] for row in matrix]
            add_row(augmented, cols, candidate)
            if positive_definite(augmented):
                return None, {}, candidate
    return None, {}, None


def solve(raw, log=None):
    edges = packets(raw)
    if edges is None:
        return None, None
    names = list(dict.fromkeys(abs(t) for c in raw for t in c))
    parity = Parities(names)
    while True:
        edges, changed = substitute(edges, parity)
        if edges is None:
            return False, None
        if changed:
            continue
        model = {}
        complete = True
        for group in components(edges):
            yes, part, equal = inspect(group)
            if yes is False:
                return False, None
            if equal is not None:
                a, b, c = equal
                if log is not None:
                    log.append(equal)
                if not (parity.join(abs(a), abs(b), (a<0) ^ (b<0)) and
                        parity.join(abs(a), abs(c), (a<0) ^ (c<0))):
                    return False, None
                break
            if yes:
                model.update(part)
            else:
                complete = False
        else:
            if not complete:
                return None, None
            lifted = {}
            for v in names:
                root, offset = parity.locate(v)
                lifted[v] = model.get(root,0) ^ offset
            if not all(any(lifted[abs(t)] == (t>0) for t in c) for c in raw):
                raise ArithmeticError("model failed on original clauses")
            return True, lifted


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="original DIMACS input of width at most three")
    args = parser.parse_args()
    decision, _ = solve(dimacs(args.source))
    print({True:"SAT", False:"UNSAT", None:"UNRESOLVED"}[decision])
