"""Source-faithful interval lifts with a supplied, separated, normalized hypermetric distance table."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pnp_interval_field import Network

ANTICANONICAL = (3, 1, 1, 1, 1, 1, 1, 1)


def exceptional(i):
    return (0, *(int(j == i) * -1 for j in range(1, 8)))


def line(i, j):
    return (1, *(int(k in (i, j)) for k in range(1, 8)))


def form(u, v):
    return u[0] * v[0] - sum(a * b for a, b in zip(u[1:], v[1:]))


def antipode(v):
    return tuple(a - b for a, b in zip(ANTICANONICAL, v))


def reflect(p, indices):
    r = (1, *(int(i in indices) for i in range(1, 8)))
    k = form(p, r)
    return tuple(a + k * b for a, b in zip(p, r))


HALF = [exceptional(i) for i in range(1, 8)] + [
    line(i, j) for i, j in combinations(range(1, 8), 2)
]
POINTS = tuple(HALF + [antipode(p) for p in HALF])
INDEX = {p: i for i, p in enumerate(POINTS)}
DIST = tuple(tuple(1 + form(p, q) for q in POINTS) for p in POINTS)
OPPOSITE = tuple(INDEX[antipode(p)] for p in POINTS)
LOW = INDEX[exceptional(1)]
HIGH = OPPOSITE[LOW]


def unit_wire(a, b, u, v, c, w, d):
    return [
        (u, (a, c)),
        (u, (b, c)),
        (u, (a, d)),
        (u, (b, d)),
        (v, (a, c)),
        (v, (b, c)),
        (w, (a, d)),
        (w, (b, d)),
        (a, (v, w)),
        (b, (v, w)),
    ]


def reflected_wire():
    b = (
        exceptional(1),
        exceptional(2),
        exceptional(4),
        exceptional(6),
        line(1, 2),
        line(3, 6),
        antipode(line(4, 7)),
    )

    def middle(v):
        # The permutation sends 1 to 2, 2 to 4 and 4 to 1.
        out = list(v)
        for a, c in ((1, 2), (2, 4), (4, 1)):
            out[c] = v[a]
        return reflect(out, (1, 3, 4))

    def final(v):
        return antipode(reflect(reflect(v, (2, 4, 5)), (2, 6, 7)))

    body = []
    for change in (lambda v: v, middle, final):
        body.extend(unit_wire(*(INDEX[change(v)] for v in b)))
    return tuple(sorted({(v, tuple(sorted(row))) for v, row in body}))


WIRE = reflected_wire()
WIRE_POINTS = tuple(sorted({p for v, row in WIRE for p in (v, *row)}))


@dataclass(frozen=True)
class Coordinate:
    seeds: tuple
    points: tuple


def local_index(mask, indices):
    return sum(((mask >> v) & 1) << i for i, v in enumerate(indices))


def assemble(a, b, evaluate):
    scope = tuple(sorted(set(a.seeds + b.seeds)))
    ia = [scope.index(k) for k in a.seeds]
    ib = [scope.index(k) for k in b.seeds]
    values = tuple(
        evaluate(a.points[local_index(k, ia)], b.points[local_index(k, ib)])
        for k in range(1 << len(scope))
    )
    return Coordinate(scope, values)


@lru_cache(maxsize=8192)
def independent_distance(left, right):
    return sum(DIST[x][y] * k * m for x, k in left for y, m in right)


class ProperLift:
    denominator = 768

    def __init__(self, source):
        self.original = source
        self.master = {v: i for i, v in enumerate(source.parents, 1)}
        self.coordinates = {}
        self.copies = []
        directions = {}
        lo, hi = self.master[source.low], self.master[source.high]
        for name in self.master.values():
            if name in (lo, hi):
                dirs = Coordinate((), (int(name == hi),))
            else:
                dirs = Coordinate((name,), (0, 1))
            directions[name] = dirs
        last = len(self.master)
        seed = last
        rows = []
        for head, parents in source.rows():
            seed += 3
            rowseeds = (seed - 2, seed - 1, seed)
            # The selector chooses which independently coloured parent the head copies.
            tags = (
                Coordinate(
                    rowseeds, tuple((i >> ((i >> 2) & 1)) & 1 for i in range(8))
                ),
                Coordinate((seed - 2,), (0, 1)),
                Coordinate((seed - 1,), (0, 1)),
            )
            ports = []
            for old, tag in zip((head, parents[0], parents[-1]), tags):
                last += 1
                port = last
                ports.append(port)
                directions[port] = tag
                anchor = self.master[old]
                lift = {LOW: anchor, HIGH: port}
                for p in WIRE_POINTS:
                    if p in lift:
                        continue
                    last += 1
                    lift[p] = last

                    def image(a, b, p=p):
                        if a == b:
                            return HIGH if a else LOW
                        return OPPOSITE[p] if a else p

                    self.coordinates[last] = assemble(directions[anchor], tag, image)
                rows.extend((lift[h], tuple(lift[x] for x in ps)) for h, ps in WIRE)
                self.copies.append((anchor, port, dict(lift)))
            rows.append((ports[0], tuple(ports[1:])))
        for v, tag in directions.items():
            self.coordinates[v] = Coordinate(
                tag.seeds, tuple(HIGH if i else LOW for i in tag.points)
            )
        self.histograms = {
            v: tuple(sorted(Counter(c.points).items()))
            for v, c in self.coordinates.items()
        }
        self.net = Network.make(rows, lo, hi, self.coordinates)

    def numerator(self, i, j):
        """Average the squared distance over at most eight shared random bits, exactly."""
        if i == j:
            return 0
        a, b = self.coordinates[i], self.coordinates[j]
        if set(a.seeds).isdisjoint(b.seeds):
            raw = independent_distance(self.histograms[i], self.histograms[j])
            size = len(a.points) * len(b.points)
        else:
            data = assemble(a, b, lambda x, y: DIST[x][y])
            raw = sum(data.points)
            size = len(data.points)
        return raw * (256 // size)

    def distance(self, i, j):
        return Fraction(self.numerator(i, j), self.denominator)

    def extend(self, word):
        if not self.original.accepts(word):
            raise ValueError("word fails original interval system")
        result = {i: word[v] for v, i in self.master.items()}
        for anchor, port, lift in self.copies:
            for v in lift.values():
                result[v] = result[anchor]
        if not self.net.accepts(result):
            raise ArithmeticError("Boolean extension")
        return result

    def read(self, word):
        if not self.net.accepts(word):
            raise ValueError("word fails lifted interval system")
        result = {v: word[i] for v, i in self.master.items()}
        if not self.original.accepts(result):
            raise ArithmeticError("Boolean projection")
        return result


def cli():
    import argparse, json
    from pathlib import Path
    from pnp_interval_field import compile_source, network_cnf
    from pnp_median_frame import dimacs
    from pnp_dual_numbers import write_dimacs

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--cnf", type=Path)
    parser.add_argument(
        "--distances", type=Path, help="write the integer table in units of 1/768"
    )
    args = parser.parse_args()
    original, _ = compile_source(dimacs(args.source))
    lift = ProperLift(original)
    names = list(lift.net.parents)
    print(
        len(names),
        "states;",
        len(lift.net.rows()),
        "interval rules; normalized endpoints",
        lift.net.low,
        lift.net.high,
    )
    if args.cnf:
        write_dimacs(network_cnf(lift.net), args.cnf)
    if args.distances:
        obj = dict(
            names=names,
            low=lift.net.low,
            high=lift.net.high,
            denominator=lift.denominator,
            distances=[[lift.numerator(u, v) for v in names] for u in names],
        )
        args.distances.write_text(
            json.dumps(obj, separators=(",", ":")), encoding="utf8"
        )


if __name__ == "__main__":
    cli()
