"""Construct an exact feasible pair-moment matrix on the affine quotient of a sparse NAE input."""
import argparse
from collections import deque
from fractions import Fraction
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

from pnp_median_frame import dimacs
from pnp_nae_energy import Parities, packets, substitute


def radial_coefficients():
    """Convolve the signed radius-six function on the nine-regular tree of triangles."""
    radius = 6
    size = 2 * radius + 1
    f = [Fraction(-1, 4) ** r if r <= radius else Fraction(0) for r in range(size)]

    def adjacent(values):
        return [18 * values[1]] + [
            values[r-1] + values[r] + (16 * values[r+1] if r+1 < size else 0)
            for r in range(1, size)
        ]

    previous = f
    current = adjacent(f)
    total = [a + f[1] * b for a, b in zip(f, current)]
    for k in range(1, radius):
        factor = 18 if k == 1 else 16
        following = [a - b - factor * c for a, b, c in zip(adjacent(current), current, previous)]
        previous, current = current, following
        total = [a + f[k+1] * b for a, b in zip(total, current)]
    gram = [Fraction(8, 63) * x for x in total]
    gram[0] += Fraction(1, 63)
    return gram


def high_girth(edges, names, min_excluded=28):
    """Test for Berge cycles, counting distinct edge nodes in the incidence graph."""
    ids = {v: i for i, v in enumerate(names)}
    graph = [[] for _ in range(len(names) + len(edges))]
    for j, edge in enumerate(edges, len(names)):
        for t in edge:
            v = ids[abs(t)]
            graph[v].append(j)
            graph[j].append(v)
    if any(len(graph[i]) > 9 for i in range(len(names))):
        return False
    for source in range(len(names)):
        depth, parent = {source: 0}, {source: -1}
        queue = deque([source])
        while queue:
            v = queue.popleft()
            if depth[v] >= min_excluded:
                continue
            for w in graph[v]:
                if w not in depth:
                    depth[w], parent[w] = depth[v]+1, v
                    queue.append(w)
                elif parent[v] != w and depth[v]+depth[w]+1 <= 2*min_excluded:
                    return False
    return True


def gram(edges):
    """Return ordered master names and rational entries; a qualified matrix says only pair-feasible."""
    names = sorted({abs(t) for edge in edges for t in edge})
    if any(len(e) != 3 or len({abs(t) for t in e}) != 3 for e in edges):
        raise ValueError("expected signed triples on distinct master vertices")
    if not high_girth(edges, names):
        return None
    graph = {v: [] for v in names}
    for edge in edges:
        for a, b in combinations(edge, 2):
            sign = 1 if (a > 0) == (b > 0) else -1
            graph[abs(a)].append((abs(b), sign))
            graph[abs(b)].append((abs(a), sign))
    coeff = radial_coefficients()
    matrix = []
    for start in names:
        seen = {start: (0, 1)}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            depth, sign = seen[v]
            if depth+1 == len(coeff):
                continue
            for w, edge_sign in graph[v]:
                if w not in seen:
                    seen[w] = (depth+1, sign*edge_sign)
                    queue.append(w)
        matrix.append([coeff[seen[w][0]] * seen[w][1] if w in seen else Fraction(0) for w in names])
    return names, matrix


def raw_gram(raw):
    rows = packets(raw)
    if rows is None:
        return None
    parity = Parities({abs(t) for c in raw for t in c})
    while True:
        rows, changed = substitute(rows, parity)
        if rows is None:
            return None
        if not changed:
            break
    reduced = gram(rows)
    if reduced is None:
        return None
    used, matrix = reduced
    projection = {v: parity.locate(v) for v in sorted(parity.parent)}
    all_roots = sorted({root for root, _ in projection.values()})
    index = {v: i for i, v in enumerate(used)}
    expanded = [[matrix[index[u]][index[v]] if u in index and v in index else Fraction(u == v)
                 for v in all_roots] for u in all_roots]
    return all_roots, expanded, projection


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="original DIMACS input of width at most three")
    parser.add_argument("--matrix", type=Path, help="save a new exact scaled matrix on the master variables")
    args = parser.parse_args()
    result = raw_gram(dimacs(args.source))
    if result is None:
        print("OUTSIDE_CERTIFIED_FAMILY")
        return
    if args.matrix is not None:
        names, matrix, projection = result
        denominator = lcm(*(entry.denominator for entry in radial_coefficients()))
        with args.matrix.open("x", encoding="utf8") as stream:
            json.dump(dict(names=names, projection=projection, denominator=denominator,
                           entries=[[int(x*denominator) for x in row] for row in matrix]), stream)
            stream.write("\n")
    print("PAIR_RELAXATION_FEASIBLE")


if __name__ == "__main__":
    main()
