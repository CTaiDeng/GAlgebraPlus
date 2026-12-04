"""Exact three-literal spin fields, Boolean readback and a fixed three-dimensional compiler."""

from itertools import combinations, product

# All six integer directions have common squared length two.
A, B, C, D, E, F = ((1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1))


def opposite(v):
    return tuple(-x for x in v)


def signed_vector(directions, literal):
    direction = directions[abs(literal)]
    return direction if literal > 0 else opposite(direction)


def squares(v):
    return sum(x * x for x in v)


def add_vectors(vectors):
    return tuple(map(sum, zip(*vectors)))


def check_field(rows, directions):
    """Verify a common-scale integer Gram factor and try the antipodal readback in any rank."""
    rows = tuple(map(tuple, rows))
    directions = {i: tuple(v) for i, v in directions.items()}
    if any(len(row) != 3 or 0 in row for row in rows):
        raise ValueError("expected signed triples")
    names = {abs(t) for row in rows for t in row}
    if set(directions) != names:
        raise ValueError("field domain differs from the observed spin names")
    if not names:
        return {}
    sample = directions[min(names)]
    dim, norm = len(sample), squares(sample)
    if not dim or not norm:
        raise ValueError("zero vector length")
    if any(
        len(v) != dim or any(type(x) is not int for x in v) or squares(v) != norm
        for v in directions.values()
    ):
        raise ValueError("expected integer vectors of one common positive length")
    rounded = {i: int(v < opposite(v)) for i, v in directions.items()}
    all_paired = True
    for row in rows:
        values = tuple(signed_vector(directions, t) for t in row)
        if squares(add_vectors(values)) != norm:
            raise ValueError("a ternary row fails its Gram equality")
        if not any(u == opposite(v) for u, v in combinations(values, 2)):
            all_paired = False
    if all_paired:
        if not all(len({rounded[abs(t)] ^ (t < 0) for t in row}) == 2 for row in rows):
            raise ArithmeticError("antipodal readback failed an original spin row")
        return rounded
    return None


def wire(x, y, private):
    """Three balanced quartets force y=x while permitting opposite terminal directions."""
    b, c, d, e, f = private
    return ((x, b, -c, -d), (-y, -b, -e, -f), (c, -d, -e, f))


def balanced(values, row):
    return 2 * sum(values[abs(t)] ^ (t < 0) for t in row) == len(row)


def facets(quartets):
    return tuple(triple for quartet in quartets for triple in combinations(quartet, 3))


def balance_triples(triples):
    """Preserve every old Boolean fibre by balanced four-term equations and provide its rank-3 field."""
    triples = tuple(tuple(row) for row in triples)
    if any(len(row) != 3 or 0 in row for row in triples):
        raise ValueError("expected signed triples")
    names = {abs(t) for row in triples for t in row}
    next_name = max(names, default=0) + 1
    directions = dict.fromkeys(names, A)
    quartets = []
    auxiliaries = []
    for original in triples:
        row = original
        new_wire = None
        if all(t > 0 for t in row) or all(t < 0 for t in row):
            x = abs(row[0])
            y, b, c, d, e, f = range(next_name, next_name + 6)
            next_name += 6
            new_wire = (x, y, b, c, d, e, f)
            quartets.extend(wire(x, y, (b, c, d, e, f)))
            directions.update(zip((y, b, c, d, e, f), (opposite(A), B, C, D, E, F)))
            row = ((y if row[0] > 0 else -y), *row[1:])
        slack = next_name
        next_name += 1
        directions[slack] = opposite(
            add_vectors([signed_vector(directions, t) for t in row])
        )
        quartets.append((*row, slack))
        auxiliaries.append((row, slack, new_wire))
    return tuple(quartets), directions, auxiliaries


def lift_word(values, auxiliaries):
    """Lift a prescribed mixed source word across the very same quartets."""
    word = dict(values)
    for row, slack, new_wire in auxiliaries:
        if new_wire:
            x, y, b, c, d, e, f = new_wire
            bit = word[x]
            word.update({y: bit, b: bit, c: bit, d: bit, e: 1 - bit, f: 1 - bit})
        count = sum(word[abs(t)] ^ (t < 0) for t in row)
        if count not in (1, 2):
            raise ValueError("cannot extend a monochromatic source row")
        word[slack] = 2 - count
    return word


def linear_root(quartets, budget):
    """Solve M s=0, s_i in {-1,1}, when one normalized enumeration fits the given budget."""
    from fractions import Fraction

    quartets = tuple(map(tuple, quartets))
    if budget < 1:
        raise ValueError("positive root budget required")
    names = sorted({abs(t) for row in quartets for t in row})
    if any(len(q) not in (2, 4) or 0 in q for q in quartets):
        raise ValueError("expected signed pairs or quartets")
    basis = {}
    for row in quartets:
        a = {}
        for t in row:
            v = abs(t)
            a[v] = a.get(v, 0) + (1 if t > 0 else -1)
        a = {v: Fraction(q) for v, q in a.items() if q}
        while a:
            p = min(a)
            if p not in basis:
                factor = a[p]
                basis[p] = {v: q / factor for v, q in a.items()}
                break
            factor = a[p]
            for v, q in basis[p].items():
                value = a.get(v, 0) - factor * q
                if value:
                    a[v] = value
                else:
                    a.pop(v, None)
    free = [v for v in names if v not in basis]
    d = len(free)
    if names and not d:
        return False, {}, d
    if (1 << max(0, d - 1)) > budget:
        return None, {}, d
    for tail in product((1, -1), repeat=max(0, d - 1)):
        s = dict(zip(free, (1, *tail)))
        for p in sorted(basis, reverse=True):
            s[p] = -sum(q * s[v] for v, q in basis[p].items() if v != p)
            if abs(s[p]) != 1:
                break
        else:
            word = {v: int(x < 0) for v, x in s.items()}
            if not all(balanced(word, row) for row in quartets):
                raise ArithmeticError("linear readback failed an original quartet")
            return True, word, d
    return False, {}, d


def guarded_field(raw):
    """Encode the original root using three exceptional quartets and five off-line names."""
    from pnp_palette_fibres import compile_matching

    raw = tuple(map(tuple, raw))
    if any(len(row) > 3 or 0 in row for row in raw):
        raise ValueError("expected nonzero literals and clauses of width at most three")
    names = sorted({abs(t) for row in raw for t in row})
    compact = {v: i for i, v in enumerate(names, 1)}
    switch = len(names) + 1
    aux = switch
    guarded = [(switch, -switch)]
    for row in raw:
        signed = tuple(compact[abs(t)] if t > 0 else -compact[abs(t)] for t in row)
        if len(signed) < 3:
            guarded.append((-switch, *signed))
        else:
            aux += 1
            a, b, c = signed
            guarded.extend(((-switch, a, aux), (-aux, b, c)))
    compiled = compile_matching(guarded)
    sites = {v: i for i, v in enumerate(compiled.names, 1)}
    reference = compiled.reference
    # The guard-off word sets every guarded CNF variable to zero.
    bits = dict.fromkeys(range(1, reference + 1), 0)
    for i in range(len(compiled.rows)):
        private = reference + i + 1
        local = compiled.triples[2 * i : 2 * i + 2]
        for bit in (0, 1):
            bits[private] = bit
            if all(len({bits[abs(t)] ^ (t < 0) for t in r}) == 2 for r in local):
                break
        else:
            raise ArithmeticError("known guard-off word failed its local lift")
    field = {v: opposite(A) if bit else A for v, bit in bits.items()}
    next_name = max(field) + 1
    equations = []
    for i, row in enumerate(compiled.triples, next_name):
        field[i] = opposite(add_vectors([signed_vector(field, t) for t in row]))
        equations.append((*row, i))
    private = range(
        next_name + len(compiled.triples), next_name + len(compiled.triples) + 5
    )
    field.update(zip(private, (B, C, D, E, F)))
    equations.extend(wire(sites[switch], -reference, private))
    return tuple(equations), field, {v: sites[i] for v, i in compact.items()}, reference


def cli():
    import argparse
    import json
    from pathlib import Path
    from pnp_median_frame import dimacs
    from pnp_balanced_quartets import balanced_root

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="original width-three DIMACS CNF")
    parser.add_argument(
        "--read-field",
        type=Path,
        help="verify a supplied common-scale integer field against the chart rebuilt from this source",
    )
    parser.add_argument(
        "--write-field",
        type=Path,
        help="export balanced rows and their verified integer Gram factor",
    )
    parser.add_argument(
        "--budget",
        type=int,
        help="maximum number of normalized words for matching or real-kernel readback",
    )
    args = parser.parse_args()
    raw = tuple(map(tuple, dimacs(args.source)))
    equations, field, sites, ref = guarded_field(raw)
    if args.read_field:
        data = json.loads(args.read_field.read_text(encoding="utf-8"))
        if (
            data["quartets"] != list(map(list, equations))
            or data["source_sites"] != list(map(list, sites.items()))
            or data["reference"] != ref
        ):
            raise ValueError("supplied chart differs from the original input")
        field = {int(v): tuple(vec) for v, vec in data["vectors"].items()}
    rows = facets(equations)
    rounded = check_field(rows, field)
    if any(any(add_vectors([signed_vector(field, t) for t in q])) for q in equations):
        raise ArithmeticError("unbalanced vector quartet")
    if args.write_field:
        args.write_field.write_text(
            json.dumps(
                dict(
                    quartets=equations,
                    vectors=field,
                    source_sites=list(sites.items()),
                    reference=ref,
                )
            )
            + "\n",
            encoding="utf-8",
        )
    print(
        f"{len(equations)} balanced rows, {len(field)} spins, verified {len(next(iter(field.values())))}-coordinate field"
    )
    ans, word = (True, rounded) if rounded is not None else (None, {})
    if ans is None and args.budget is not None:
        ans, word, method = balanced_root(equations, args.budget)
        print(f"Boolean readback by {method[0]} ({method[1]})")
    if ans is True:
        reference = word[ref]
        assignment = tuple(
            v if word.get(i, 0) != reference else -v for v, i in sites.items()
        )
        if not all(set(assignment).intersection(row) for row in raw):
            raise ArithmeticError("original CNF rejected the returned Boolean word")
        print("SAT")
        print("v", *assignment, 0)
    else:
        print("UNSAT" if ans is False else "UNKNOWN")


if __name__ == "__main__":
    cli()
