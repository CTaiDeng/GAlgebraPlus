"""Count or decide the common zero fibre of quadratic laws extracted from a raw 3-CNF.

A monomial is the bitset of its variables (zero denotes 1). Polynomials are
sets of monomials with coefficients in F2. All counts refer to occurring names.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import sys
from typing import Optional

from pnp_median_frame import dimacs


def bits(word):
    while word:
        bit = word & -word
        yield bit
        word ^= bit


def xor_sum(values):
    total = 0
    for value in values:
        total ^= value
    return total


def toggle(poly, term):
    if term in poly:
        poly.remove(term)
    else:
        poly.add(term)


def product(left, right):
    out = set()
    for a in left:
        for b in right:
            toggle(out, a | b)
    return out


def evaluate(poly, point):
    return sum((point & m) == m for m in poly) % 2


def compile_source(raw):
    rows = [tuple(row) for row in raw]
    if any(len(row) > 3 or 0 in row for row in rows):
        raise ValueError("expected width at most three and nonzero literal names")
    names = sorted({abs(v) for row in rows for v in row})
    columns = {v: 1 << i for i, v in enumerate(names)}
    groups = defaultdict(set)
    for row in rows:
        if any(-v in row for v in row):
            continue
        support = tuple(sorted({abs(v) for v in row}))
        groups[support].add(sum(1 << i for i, v in enumerate(support) if -v in row))
    polys = []
    n = len(names)
    for support, forbidden in sorted(groups.items()):
        axes = [columns[v] for v in support]
        if len(axes) == 3 and len(forbidden) == 1:
            word, = forbidden
            factors = [{v} if word >> i & 1 else {0, v} for i, v in enumerate(axes)]
            aux = 1 << n
            n += 1
            polys.extend([product(*factors[:2]) ^ {aux}, product({aux}, factors[2])])
            continue
        sets = [forbidden]
        if len(axes) == 3 and len(forbidden) % 2:
            first, other = sorted(forbidden)[:2]
            sets = [forbidden - {first}, {first, other}]
        for subset in sets:
            table = [int(word in subset) for word in range(1 << len(axes))]
            for j in range(len(axes)):
                bit = 1 << j
                for word in range(len(table)):
                    if word & bit:
                        table[word] ^= table[word ^ bit]
            poly = {sum(axis for i, axis in enumerate(axes) if m >> i & 1)
                    for m, on in enumerate(table) if on}
            polys.append(poly)
    return n, polys


def insert(word, bank):
    while word:
        k = word.bit_length() - 1
        if k not in bank:
            bank[k] = word
            return True
        word ^= bank[k]
    return False


def linear_solution(n, equations):
    """Affine forms for all old coordinates over the free coordinates, or None."""
    pivots = {}
    for left, rhs in equations:
        word = (left << 1) | rhs
        while word > 1:
            k = word.bit_length() - 2
            if k not in pivots:
                pivots[k] = word
                break
            word ^= pivots[k]
        if word == 1:
            return None
    forms = []
    free = 0
    for i in range(n):
        if i not in pivots:
            free += 1
            forms.append(1 << free)
        else:
            row = pivots[i]
            forms.append((row & 1) ^ xor_sum(forms[b.bit_length()-1]
                         for b in bits((row >> 1) ^ (1 << i))))
    return forms, free


def substitute(polys, forms):
    terms = []
    for f in forms:
        row = set(bits(f >> 1))
        if f & 1:
            row.add(0)
        terms.append(row)
    cache = {0: {0}}
    result = []
    for poly in polys:
        out = set()
        for m in poly:
            if m not in cache:
                a = m & -m
                cache[m] = (terms[a.bit_length()-1] if m == a else
                            product(terms[a.bit_length()-1], terms[(m ^ a).bit_length()-1]))
            out ^= cache[m]
        result.append(out)
    return result


def project(shifts, polys):
    """Eliminate translation coordinates. Return rank and quotient equations."""
    pivot = {}
    remaining = []
    for shift, poly in zip(shifts, polys):
        while shift:
            k = shift.bit_length() - 1
            if k not in pivot:
                pivot[k] = shift, poly
                break
            other, q = pivot[k]
            shift ^= other
            poly = poly ^ q
        if not shift and poly:
            remaining.append(poly)
    return len(pivot), remaining


def reduce_system(n, polys, lifts=None):
    """Optionally record the affine maps and translation systems for one original-word lift."""
    free_power = 0
    while True:
        all_axes = (1 << n) - 1
        pairs = sorted({m for p in polys for m in p if m & (m - 1)})
        active = 0
        for pair in pairs:
            active |= pair
        pure = all_axes ^ active
        if pure:
            shifts = [xor_sum(m for m in p if m and m & pure and not (m & (m-1))) for p in polys]
            if lifts is not None:
                lifts.append(("translation", tuple(bits(active)), None, shifts, polys))
            rank, polys = project(shifts, [{m for m in p if not m & pure} for p in polys])
            free_power += bin(pure).count("1") - rank
            new = {b: 1 << i for i, b in enumerate(bits(active))}
            polys = [{sum(new[b] for b in bits(m)) for m in p} for p in polys]
            n = len(new)
            continue

        ids = {m: 1 << i for i, m in enumerate(pairs)}
        split = [sum(ids[m] for m in p if m in ids) for p in polys]
        affine = [{m for m in p if m not in ids} for p in polys]
        # Row reduction on the quadratic coefficients also finds hidden affine equations.
        quad_basis = {}
        affine_rows = []
        for qword, a in zip(split, affine):
            while qword:
                k = qword.bit_length()-1
                if k not in quad_basis:
                    quad_basis[k] = qword, a
                    break
                v, b = quad_basis[k]
                qword ^= v
                a = a ^ b
            if not qword and a:
                affine_rows.append((xor_sum(m for m in a if m), int(0 in a)))
        polys = [{pairs[b.bit_length()-1] for b in bits(w)} | a for w, a in quad_basis.values()]
        if affine_rows:
            solution = linear_solution(n, affine_rows)
            if solution is None:
                return 0, [{0}], free_power
            forms, n = solution
            if lifts is not None:
                lifts.append(("affine", forms))
            polys = substitute(polys, forms)
            continue
        if not polys:
            return 0, [], free_power + n

        polar = {}
        for p in polys:
            neighbours = defaultdict(int)
            for m in p:
                if m not in ids:
                    continue
                a = m & -m
                b = m ^ a
                neighbours[a] ^= b
                neighbours[b] ^= a
            for row in neighbours.values():
                insert(row, polar)
            if len(polar) == n:
                break
        if len(polar) == n:
            return n, polys, free_power

        forms, dim = linear_solution(n, ((v, 0) for v in polar.values()))
        basis = [0] * dim
        for i, form in enumerate(forms):
            for b in bits(form >> 1):
                basis[b.bit_length()-1] |= 1 << i
        shifts = [sum((evaluate(p, v) ^ int(0 in p)) << j for j, v in enumerate(basis))
                  for p in polys]
        complement = sum(1 << i for i in polar)
        if lifts is not None:
            lifts.append(("translation", tuple(bits(complement)), basis, shifts, polys))
        new = {b: 1 << i for i, b in enumerate(bits(complement))}
        restricted = [{sum(new[b] for b in bits(m)) for m in p if m & complement == m}
                      for p in polys]
        rank, polys = project(shifts, restricted)
        free_power += dim - rank
        n -= dim


def gauss(n, poly):
    """Signed character sum on a Boolean cube by summing an interacting pair."""
    p = poly.copy()
    power = n
    while True:
        pair = next((m for m in p if m & (m-1)), None)
        if pair is None:
            if p - {0}:
                return 0
            return -(1 << power) if 0 in p else (1 << power)
        u = pair & -pair
        v = pair ^ u
        left = {m ^ u for m in p if m & u and m != pair}
        right = {m ^ v for m in p if m & v and m != pair}
        p = {m for m in p if not m & pair} ^ product(left, right)
        power -= 1


@dataclass(frozen=True)
class Result:
    answer: Optional[bool]
    count: Optional[int]
    method: str
    dimension: int
    outputs: int


def solve(raw, character_limit=None, codimension=2):
    from pnp_field_pencil import field_root
    raw = [tuple(row) for row in raw]
    n, polys = compile_source(raw)
    n, polys, free = reduce_system(n, polys)
    r = len(polys)
    def result(answer, count, method):
        return Result(answer, None if count is None else count << free, method, n, r)
    if not n:
        count = int(not any(0 in p for p in polys))
        return result(bool(count), count, "affine")
    reply = field_root(n, polys, codimension)
    if reply is not None and reply[1] is not None:
        return result(*reply)
    if character_limit is None:
        character_limit = max(64, 4 * (1 + len(raw) + sum(map(len, raw))))
    if 1 << r <= character_limit:
        phase = set()
        total = 1 << n
        for j in range(1, 1 << r):
            phase ^= polys[(j & -j).bit_length()-1]
            total += gauss(n, phase)
        count, rem = divmod(total, 1 << r)
        if rem or count < 0:
            raise ArithmeticError("invalid character normalization")
        return result(bool(count), count, "quadratic characters")
    if reply is not None:
        return result(*reply)
    return result(None, None, "unresolved")


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    value = solve(dimacs(args.source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[value.answer])
    if value.count is not None:
        print(f"models on occurring variables: {value.count}")
    print(f"quadratic quotient: {value.dimension} variables, {value.outputs} outputs; {value.method}")


if __name__ == "__main__":
    main()
