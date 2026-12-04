"""Solve signed not-all-equal packets using exact boundary tables and signed Fano ports."""
import argparse
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
import sys

from pnp_median_frame import dimacs
from pnp_nae_energy import Parities, components, inspect, packets, substitute


def fano_triples(edges):
    """Find three signed terminals forced equal by the six lines of an open Fano plane."""
    incident = {}
    for edge in edges:
        for literal in edge:
            centre = abs(literal)
            sides = [(abs(t), (t < 0) ^ (literal < 0)) for t in edge if abs(t) != centre]
            incident.setdefault(centre, []).append(sides)
    patterns = {}
    for centre, pairs in incident.items():
        for first, second in combinations(pairs, 2):
            offsets = dict(first + second)
            if len(offsets) != 4:
                continue
            outside = tuple(sorted(offsets))
            first_name = outside[0]
            flip = offsets[first_name]
            relative = tuple(offsets[v] ^ flip for v in outside[1:])
            pair = first if any(v == first_name for v, _ in first) else second
            mate = next(v for v, _ in pair if v != first_name)
            choices = patterns.setdefault((outside, relative), {})
            choices.setdefault(mate, set()).add(-centre if flip else centre)
    for (outside, _), choices in patterns.items():
        if len(choices) != 3:
            continue
        for a, b, c in product(*(sorted(choices[v]) for v in outside[1:])):
            if len({abs(a), abs(b), abs(c)}) == 3:
                yield a, b, c


def join_signed(parity, a, b):
    return parity.join(abs(a), abs(b), (a < 0) ^ (b < 0))


def regions(edges, cap):
    """Enumerate separable vertex regions with zero, one or two actual exterior vertices."""
    graph = {}
    for edge in edges:
        a, b, c = (abs(t) for t in edge)
        graph.setdefault(a, set()).update((b, c))
        graph.setdefault(b, set()).update((a, c))
        graph.setdefault(c, set()).update((a, b))
    names = tuple(sorted(graph))
    for width in range(3):
        for pins in combinations(names, width):
            blocked = set(pins)
            unseen = set(names) - blocked
            while unseen:
                root = unseen.pop()
                inside = {root}
                stack = [root]
                boundary = set()
                while stack:
                    v = stack.pop()
                    for u in graph[v]:
                        if u in blocked:
                            boundary.add(u)
                        elif u in unseen:
                            unseen.remove(u)
                            stack.append(u)
                            inside.add(u)
                if boundary == blocked and len(inside) + width <= cap:
                    yield inside, pins


@dataclass
class Fibre:
    boundary: tuple
    inside: tuple
    witnesses: dict

    def extend(self, parity, model):
        exterior = []
        for v in self.boundary:
            root, bit = parity.locate(v)
            exterior.append(model.get(root, 0) ^ bit)
        witness = self.witnesses[tuple(exterior)]
        for v, value in zip(self.inside, witness):
            root, bit = parity.locate(v)
            model[root] = value ^ bit


def transfer(edges, inside, boundary):
    """Tabulate exact extensions, retaining the joint word needed for each boundary fibre."""
    inside = tuple(sorted(inside))
    support = set(inside)
    touched, rest = [], []
    for row in edges:
        (touched if any(abs(t) in support for t in row) else rest).append(row)
    names = boundary + inside
    position = {v: j for j, v in enumerate(names)}
    tests = [[(position[abs(t)], t < 0) for t in row] for row in touched]
    witnesses = {}
    for tail in product((0, 1), repeat=len(names) - 1):
        word = (0,) + tail
        if not all(len({word[i] ^ sign for i, sign in row}) > 1 for row in tests):
            continue
        k = len(boundary)
        witnesses.setdefault(word[:k], word[k:])
        if k:
            witnesses.setdefault(tuple(1-b for b in word[:k]), tuple(1-b for b in word[k:]))
        if len(witnesses) == 1 << k:
            break
    return rest, Fibre(boundary, inside, witnesses)


def solve(raw, stats=None):
    edges = packets(raw)
    if edges is None:
        return None, None
    names = list(dict.fromkeys(abs(t) for row in raw for t in row))
    cap = max(7, (2 + sum(map(len, raw))).bit_length() - 1)
    parity = Parities(names)
    fibres = []
    while True:
        edges, changed = substitute(edges, parity)
        if edges is None:
            return False, None
        if changed:
            continue
        count = 0
        for a, b, c in fano_triples(edges):
            if not join_signed(parity, a, b) or not join_signed(parity, a, c):
                return False, None
            count += 1
        if count:
            if stats is not None:
                stats.append(("fano", count))
            continue
        region = next(regions(edges, cap), None)
        if region is not None:
            edges, fibre = transfer(edges, *region)
            if stats is not None:
                stats.append(("boundary", len(fibre.inside), len(fibre.boundary), len(fibre.witnesses)))
            if not fibre.witnesses:
                return False, None
            fibres.append(fibre)
            if len(fibre.boundary) == 2 and len(fibre.witnesses) == 2:
                a, b = fibre.boundary
                x, y = next(iter(fibre.witnesses))
                if not parity.join(a, b, x ^ y):
                    return False, None
            continue
        model = {}
        complete = True
        for group in components(edges):
            ok, part, equal = inspect(group)
            if ok is False:
                return False, None
            if equal:
                a, b, c = equal
                if not (join_signed(parity, a, b) and join_signed(parity, a, c)):
                    return False, None
                if stats is not None:
                    stats.append(("energy", 1))
                break
            if ok:
                model.update(part)
            else:
                complete = False
        else:
            if not complete:
                return None, None
            for fibre in reversed(fibres):
                fibre.extend(parity, model)
            original = {}
            for v in names:
                root, bit = parity.locate(v)
                original[v] = model.get(root, 0) ^ bit
            if not all(any(original[abs(t)] == (t > 0) for t in row) for row in raw):
                raise ArithmeticError("boundary lift failed on an original clause")
            return True, original


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="original DIMACS input of width at most three")
    args = parser.parse_args()
    answer, _ = solve(dimacs(args.source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
