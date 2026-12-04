"""Find an integer-box nearest point by subset cuts in a certified obtuse lattice superbasis."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from pnp_box_lattice import modular_fibre
from pnp_cut_energy import Quadratic
from pnp_lattice_fibres import affine_chart, integral_form, raw_system
from pnp_median_frame import dimacs
from pnp_roof_cuts import DoubleCut


def determinant(matrix):
    a = [list(row) for row in matrix]
    sign, previous = 1, 1
    for j in range(len(a) - 1):
        hit = next((i for i in range(j, len(a)) if a[i][j]), None)
        if hit is None:
            return 0
        if hit != j:
            sign = -sign
            a[j], a[hit] = a[hit], a[j]
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                a[i][k] = (a[i][k] * pivot - a[i][j] * a[j][k]) // previous
        previous = pivot
    return sign * a[-1][-1] if a else 1


def signed_frame(basis, weights):
    gram = [[sum(w * a * b for w, a, b in zip(weights, x, y)) for y in basis] for x in basis]
    signs = {}
    for i, row in enumerate(gram):
        if row[i] < sum(abs(v) for j, v in enumerate(row) if j != i):
            return None
        if i in signs:
            continue
        signs[i] = 1
        stack = [i]
        while stack:
            u = stack.pop()
            for j, value in enumerate(gram[u]):
                if u == j or not value:
                    continue
                wanted = signs[u] if value < 0 else -signs[u]
                if j in signs:
                    if signs[j] != wanted:
                        return None
                else:
                    signs[j] = wanted
                    stack.append(j)
    return [tuple(signs[j] * v for v in row) for j, row in enumerate(basis)]


@dataclass
class Nearest:
    answer: object
    nearest: object
    energy: object
    cuts: int
    reason: str


def nearest_box(n, rows, frame=None):
    rows = list(rows)
    chart = affine_chart(n, rows)
    if chart is None:
        return Nearest(False, None, None, 0, "inconsistent rational rows")
    axes, rational = chart
    d = len(axes)
    if frame is None:
        forms = [integral_form(h, c) for h, c in rational]
        if any(q != 1 for _, _, q in forms):
            return Nearest(None, None, None, 0, "canonical chart needs integer periods")
        origin = tuple(h for h, _, _ in forms)
        basis = [tuple(c.get(j, 0) for _, c, _ in forms) for j in range(d)]
        weights = (1,) * n
    else:
        origin, basis = frame["origin"], frame["directions"]
        weights = frame.get("weights", (1,) * n)
        if (len(basis) != d or len(origin) != n or len(weights) != n or
                any(len(v) != n for v in basis) or
                any(type(a) is not int for v in [origin, weights, *basis] for a in v) or
                any(w <= 0 for w in weights)):
            raise ValueError("invalid integer frame dimensions or weights")
        for row, rhs in rows:
            if sum(a * origin[i] for i, a in row.items()) != rhs or any(
                    sum(a * v[i] for i, a in row.items()) for v in basis):
                raise ValueError("frame fails the original affine equations")
        minor = abs(determinant([[v[i] for v in basis] for i in axes]))
        if not minor:
            raise ValueError("dependent frame")
        if minor > 1:
            congruences = [([v[i] for v in basis], 0) for i in range(n)]
            _, generators = modular_fibre(d, congruences, minor)
            if any(any(v) for v in generators):
                raise ValueError("frame spans only a proper sublattice")
    basis = signed_frame(basis, weights)
    if basis is None:
        return Nearest(None, None, None, 0, "the tested basis has no obtuse signing")
    def dot(v, u):
        return sum(w * a * b for w, a, b in zip(weights, v, u))
    base_gram = [[dot(v, u) for u in basis] for v in basis]
    target = [Fraction(1, 2) - a for a in origin]
    _, projection = affine_chart(d, [(dict(enumerate(row)), dot(v, target)) for row, v in zip(base_gram, basis)])
    coeff = [h.numerator // h.denominator for h, _ in projection]
    x = [v + sum(k * u[i] for k, u in zip(coeff, basis)) for i, v in enumerate(origin)]
    basis.append(tuple(-sum(v[i] for v in basis) for i in range(n)))
    pairs = {(i, j): dot(v, basis[j]) for i, v in enumerate(basis) for j in range(i)}
    if any(value > 0 for value in pairs.values()):
        raise ArithmeticError("nonobtuse pair in the accepted frame")
    for step in range(d + 1):
        current = sum(w * a * (a - 1) // 2 for w, a in zip(weights, x))
        linear = [sum(w * (a * b + b * (b - 1) // 2) for w, a, b in zip(weights, x, v)) for v in basis]
        energy = Quadratic(current, linear, pairs)
        network = DoubleCut(energy)
        lower, _, residual = network.minimum({})
        word = network.compatible(residual)
        if word is None or 2 * energy.value(word) != lower:
            raise ArithmeticError("submodular subset cut lost its integral minimum")
        if lower == 2 * current:
            if any(sum(a * x[i] for i, a in row.items()) != b for row, b in rows):
                raise ArithmeticError("nearest point left the original affine lattice")
            return Nearest(current == 0, tuple(x), current, step + 1, "globally closest integer point")
        if lower > 2 * current:
            raise ArithmeticError("empty subset missing from the cut")
        x = [a + sum(v[i] for v, chosen in zip(basis, word) if chosen) for i, a in enumerate(x)]
    raise ArithmeticError("obtuse-superbasis iteration exceeded its dimension bound")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--frame", type=Path, help="optional integer origin, lattice directions, positive integral weights")
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    raw = dimacs(args.source)
    names, n, rows = raw_system(raw)
    frame = json.loads(args.frame.read_bytes()) if args.frame else None
    r = nearest_box(n, rows, frame)
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[r.answer])
    print(r.reason, "energy", r.energy, "cuts", r.cuts)
    if r.answer is True:
        word = tuple(v if b else -v for v, b in zip(names, r.nearest))
        selected = set(word)
        if not all(any(v in selected for v in line) for line in raw):
            raise ArithmeticError("nearest point failed its original formula")
        if args.witness:
            print("v", *word, 0)


if __name__ == "__main__":
    main()
