"""Decide raw CNFs by projecting private components and solving the common affine equations."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import sys

from pnp_median_frame import dimacs, echelon, lift, reduce_row
from pnp_nae_energy import Parities


def normalize(raw):
    """Contract exactly the signed equalities entailed by complementary binary clauses."""
    names = sorted({abs(t) for row in raw for t in row})
    if 0 in names or any(len(row) > 3 for row in raw):
        raise ValueError("expected nonzero signed literals and clauses of width at most three")
    parity = Parities(names)
    rows = raw
    while True:
        kept = set()
        for row in rows:
            terms = set()
            for t in row:
                root, flip = parity.locate(abs(t))
                terms.add(-root if flip ^ (t < 0) else root)
            if not terms:
                return None, parity
            if not any(-t in terms for t in terms):
                kept.add(tuple(sorted(terms, key=abs)))
        changed = False
        for row in sorted(kept):
            if len(row) != 2:
                continue
            a, b = row
            if a < 0 or (-a, -b) not in kept:
                continue
            if not parity.join(abs(a), abs(b), 1 ^ (b < 0)):
                return None, parity
            changed = True
        rows = sorted(kept)
        if not changed:
            return rows, parity


def pack(local, axes):
    """Embed a local linear form in the dense global coordinate numbering."""
    return sum(axis for i, axis in enumerate(axes) if local >> i & 1)


def project(word, axes):
    return sum(bool(word & axis) << i for i, axis in enumerate(axes))


def orthogonal(vectors, width):
    pivots, _ = echelon((v, 0) for v in vectors)
    for j in range(width):
        if j in pivots:
            continue
        word = 1 << j
        for p, (row, _) in sorted(pivots.items()):
            if (word & row).bit_count() & 1:
                word |= 1 << p
        yield word


def affine_equations(words, width):
    origin = min(words)
    for normal in orthogonal((w ^ origin for w in words), width):
        yield normal, (normal & origin).bit_count() & 1


def local_image(axes, pivots):
    """Project an affine solution space, enumerating only small boundary words."""
    origin = 0
    columns = defaultdict(int)
    for i, axis in enumerate(axes):
        mask, offset = reduce_row(pivots, axis)
        origin |= int(offset) << i
        while mask:
            column = mask & -mask
            columns[column] |= 1 << i
            mask ^= column
    independent, _ = echelon((v, 0) for v in columns.values())
    if len(independent) == len(axes):
        return None  # Every boundary word lifts.
    values = [origin]
    for vector, _ in independent.values():
        values += [w ^ vector for w in values]
    return set(values)


@dataclass
class Component:
    boundary: tuple
    private: tuple
    extensions: dict


def tabulate(rows, boundary, private):
    names = boundary + private
    axes = {v: 1 << i for i, v in enumerate(names)}
    tests = [(sum(axes[abs(t)] for t in row), sum(axes[-t] for t in row if t < 0)) for row in rows]
    witnesses = {}
    mask = (1 << len(boundary)) - 1
    for word in range(1 << len(names)):
        outer = word & mask
        if outer not in witnesses and all(word & support != forbidden for support, forbidden in tests):
            witnesses[outer] = word >> len(boundary)
    return Component(boundary, private, witnesses)


def decompose(rows, interface, cap):
    """Use co-occurrence of private names only; distinct interiors can then be lifted jointly."""
    private_names = {abs(t) for row in rows for t in row} - interface
    parts = Parities(private_names)
    groups = defaultdict(list)
    boundary_rows = []
    for row in rows:
        inner = [abs(t) for t in row if abs(t) in private_names]
        if not inner:
            boundary_rows.append(row)
            continue
        for name in inner[1:]:
            parts.join(inner[0], name, 0)
        groups[inner[0]].append(row)
    merged = defaultdict(list)
    for name, local in groups.items():
        merged[parts.locate(name)[0]].extend(local)
    pieces = []
    for local in merged.values():
        names = {abs(t) for row in local for t in row}
        if len(names) > cap:
            return None
        boundary = tuple(sorted(names & interface))
        pieces.append(tabulate(local, boundary, tuple(sorted(names - interface))))
    for row in boundary_rows:
        pieces.append(tabulate([row], tuple(map(abs, row)), ()))
    return pieces


def independent_factors(observations):
    """Split the dual space using a basis selected from the actual local normals."""
    axes, pivots = [], {}

    def coordinates(mask):
        word = 0
        while mask and mask.bit_length() in pivots:
            row, tag = pivots[mask.bit_length()]
            mask ^= row
            word ^= tag
        return mask, word

    for normals in observations.values():
        for original in normals:
            tail, tag = coordinates(original)
            if tail:
                pivots[tail.bit_length()] = tail, tag ^ (1 << len(axes))
                axes.append(original)
    groups = Parities(range(len(axes)))
    first = {}
    for local, normals in observations.items():
        touched = 0
        for mask in normals:
            tail, tag = coordinates(mask)
            assert tail == 0
            touched |= tag
        if not touched:
            continue
        anchor = (touched & -touched).bit_length() - 1
        first[local] = anchor
        while touched:
            bit = touched & -touched
            groups.join(anchor, bit.bit_length() - 1, 0)
            touched ^= bit
    by_axis, by_table = defaultdict(list), defaultdict(list)
    for i, axis in enumerate(axes):
        by_axis[groups.locate(i)[0]].append(axis)
    for local, i in first.items():
        by_table[groups.locate(i)[0]].append(local)
    return [(directions, by_table[root]) for root, directions in by_axis.items()]


def solve_tables(tables, dimension, cap, trace=None):
    """Solve on the exact quotient by the common translation periods after affine closure."""
    base = {}
    relations = {axes: set(words) for axes, words in tables.items()}
    while True:
        extra = []
        for axes, words in relations.items():
            image = local_image(axes, base) if base else None
            if image is not None:
                words.intersection_update(image)
            if not words:
                return False, None
            extra.extend((pack(a, axes), b) for a, b in affine_equations(words, len(axes)))
        refined, ok = echelon([*base.values(), *extra])
        if not ok:
            if trace is not None:
                trace.append(("inconsistent", len(extra)))
            return False, None
        if len(refined) == len(base):
            break
        base = refined
    observations = {}
    for axes, words in relations.items():
        # After closure, a local affine table equals the projection of the parent space.
        origin = min(words)
        if (len(words) & (len(words) - 1)) == 0:
            local_rank = len(echelon((w ^ origin, 0) for w in words)[0])
            if len(words) == 1 << local_rank:
                continue
        periods = (w ^ origin for w in words if all(t ^ w ^ origin in words for t in words))
        normals = []
        for normal in orthogonal(periods, len(axes)):
            mask, _ = reduce_row(base, pack(normal, axes))
            if mask:
                normals.append(mask)
        observations[axes] = normals
    factors = independent_factors(observations)
    if trace is not None:
        sizes = [len(axes) for axes, _ in factors]
        trace.append(("quotient", dimension, len(base), sum(sizes)))
        if len(sizes) > 1:
            trace.append(("factors", tuple(sizes)))
    settings = list(base.values())
    deferred = False
    for axes, local_tables in factors:
        if len(axes) > cap:
            deferred = True
            continue
        for word in range(1 << len(axes)):
            values = [(a, word >> i & 1) for i, a in enumerate(axes)]
            representative = lift([*base.values(), *values])
            if all(project(representative, local) in relations[local] for local in local_tables):
                settings.extend(values)
                break
        else:
            return False, None
    if deferred:
        return None, None
    return True, lift(settings)


def attempt(rows, interface, cap, trace):
    pieces = decompose(rows, interface, cap)
    if pieces is None:
        return None, None
    axes = {v: 1 << i for i, v in enumerate(sorted(interface))}
    tables = {}
    for p in pieces:
        key = tuple(axes[v] for v in p.boundary)
        if key in tables:
            tables[key].intersection_update(p.extensions)
        else:
            tables[key] = set(p.extensions)
    answer, bits = solve_tables(tables, len(axes), cap, trace)
    if answer is not True:
        return answer, None
    model = {v: int(bool(bits & a)) for v, a in axes.items()}
    for p in pieces:
        local = project(bits, [axes[v] for v in p.boundary])
        word = p.extensions[local]
        model.update((v, word >> i & 1) for i, v in enumerate(p.private))
    return True, model


def solve(raw, trace=None):
    rows, parity = normalize(raw)
    if rows is None:
        return False, None
    frequencies = Counter(abs(t) for row in rows for t in row)
    cap = max(8, (2 + sum(map(len, raw))).bit_length() - 1)
    for threshold in [*sorted(set(frequencies.values())), 0]:
        interface = {v for v, count in frequencies.items() if count > threshold}
        if trace is not None:
            trace.append(("threshold", threshold, len(interface)))
        answer, model = attempt(rows, interface, cap, trace)
        if answer is None:
            continue
        if not answer:
            return False, None
        original = {}
        for v in parity.parent:
            root, bit = parity.locate(v)
            original[v] = model.get(root, 0) ^ bit
        if not all(any(original[abs(t)] == (t > 0) for t in row) for row in raw):
            raise ArithmeticError("a private extension failed the original formula")
        return True, original
    return None, None


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    answer, _ = solve(dimacs(args.source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
