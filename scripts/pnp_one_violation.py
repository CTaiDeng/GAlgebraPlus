"""Preserve 3-SAT models and isolate the unique one-violation word from all low-cost words."""
import argparse
from itertools import product
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

from pnp_median_frame import dimacs


def remainder(x, modulus):
    degree = modulus.bit_length()
    while x and x.bit_length() >= degree:
        x ^= modulus << (x.bit_length() - degree)
    return x


def field_modulus(k):
    for candidate in range(1 << k, 2 << k):
        if all(remainder(candidate, f) for deg in range(1, k // 2 + 1)
               for f in range(1 << deg, 2 << deg)):
            return candidate
    raise ArithmeticError("no irreducible modulus found")


def multiply(x, y, modulus):
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x.bit_length() == modulus.bit_length():
            x ^= modulus
        y >>= 1
    return result


def parity_masks(d, strength=2):
    """Trace all binary coordinates of the field evaluations against all binary linear forms."""
    k = (strength * d - 1).bit_length()
    q = 1 << k
    modulus = field_modulus(k)
    for z in range(q):
        columns = [0] * k
        power = 1
        for i in range(d):
            for j in range(k):
                if power >> j & 1:
                    columns[j] |= 1 << i
            power = multiply(power, z, modulus)
        for linear in range(q):
            mask = 0
            for j, column in enumerate(columns):
                if linear >> j & 1:
                    mask ^= column
            yield mask


def encode(raw, strength=2):
    if strength < 2:
        raise ValueError("the distance parameter must be at least two")
    names = {v: i + 1 for i, v in enumerate(sorted({abs(t) for row in raw for t in row}))}
    switch = len(names) + 1
    last = switch
    rules = []

    def fresh():
        nonlocal last
        last += 1
        return last

    for row in raw:
        if any(not t for t in row) or len(row) > 3:
            raise ValueError("expected width at most three and nonzero literal names")
        if any(-t in row for t in row):
            continue
        terms = tuple(dict.fromkeys(names[abs(t)] if t > 0 else -names[-t] for t in row))
        if len(terms) <= 2:
            rules.append((-switch, *terms))
        else:
            a, b, c = terms
            aux = fresh()
            rules.extend(((-switch, a, aux), (-aux, -a), (-aux, b, c)))

    data = last
    rules.extend((-v, switch) for v in range(1, data + 1) if v != switch)
    outputs = []
    for mask in parity_masks(data, strength):
        active = [i + 1 for i in range(data) if mask >> i & 1]
        out = fresh()
        outputs.append(out)
        if not active:
            rules.append((-out,))
        elif len(active) == 1:
            v = active[0]
            rules.extend(((-out, v), (out, -v)))
        else:
            acc = active[0]
            for i, v in enumerate(active[1:], 2):
                head = out if i == len(active) else fresh()
                for a, b in product((False, True), repeat=2):
                    wrong = not (a ^ b)
                    rules.append((-acc if a else acc, -v if b else v, -head if wrong else head))
                acc = head

    circuit_size = last
    repeat = ((strength - 1) * circuit_size + len(outputs) - 1) // len(outputs)
    for out in outputs:
        for _ in range(repeat):
            copy = fresh()
            rules.extend(((-copy, out), (copy, -out)))
    width = last
    base = list(dict.fromkeys(tuple(sorted(r, key=abs)) for r in rules))
    clauses = [(switch,)]
    for offset in (0, width, 2 * width):
        clauses.extend(tuple(t + offset if t > 0 else t - offset for t in r) for r in base)
    for v in range(1, width + 1):
        for a, b in ((v, v + width), (v + width, v + 2 * width), (v + 2 * width, v)):
            clauses.extend(((-a, b), (a, -b)))
    return 3 * width, clauses


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--strength", type=int, default=2)
    paths = parser.parse_args()
    n, clauses = encode(dimacs(paths.source), paths.strength)
    file = NamedTemporaryFile(mode="w", encoding="ascii", newline="\n", dir=paths.destination.parent,
                              delete=False)
    staged = Path(file.name)
    try:
        with file:
            file.write(f"p cnf {n} {len(clauses)}\n")
            file.writelines(" ".join(map(str, r)) + " 0\n" for r in clauses)
        staged.replace(paths.destination)
    finally:
        staged.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
