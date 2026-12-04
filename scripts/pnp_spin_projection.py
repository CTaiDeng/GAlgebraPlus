"""Exact existential projection for signed not-all-equal rows of arbitrary arity."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations

from pnp_affine_ports import affine_equations
from pnp_median_frame import echelon, lift, reduce_row
from pnp_phase_system import components
from pnp_spin_minimum import minimum_root
from pnp_balanced_quartets import balanced_root, exact_rows, find_quartets


def canonical(literals):
    terms = set(literals)
    if 0 in terms:
        raise ValueError("zero is not a signed name")
    if any(-v in terms for v in terms):
        return None
    if len(terms) < 2:
        return ()
    row = tuple(sorted(terms, key=abs))
    return row if row[0] > 0 else tuple(-v for v in row)


def literal(values, term):
    return values[abs(term)] ^ (term < 0)


def mixed(row, values):
    return len({literal(values, term) for term in row}) == 2


def project_one(rows, pivot):
    """Eliminate the indicated Boolean spin, keeping the exact constraints on all other names."""
    untouched = set()
    arms = []
    for row in rows:
        if pivot in row:
            arms.append(tuple(v for v in row if v != pivot))
        elif -pivot in row:
            arms.append(tuple(-v for v in row if v != -pivot))
        else:
            untouched.add(row)
    for left, right in combinations(arms, 2):
        joint = canonical((*left, *(-v for v in right)))
        if joint is not None:
            untouched.add(joint)
    return untouched, arms


def restore(values, steps):
    for pivot, arms in reversed(steps):
        required = set()
        for tail in arms:
            colours = {literal(values, t) for t in tail}
            if len(colours) == 1:
                required.add(1 - colours.pop())
        if len(required) > 1:
            raise ArithmeticError("incompatible private extensions")
        values[pivot] = min(required, default=0)
    return values


def flat_kernel(rows, limit):
    """Group excluded cosets with identical normal spaces after imposing the parent equations."""
    names = tuple(sorted({abs(v) for row in rows for v in row}))
    ids = {v: 1 << i for i, v in enumerate(names)}
    equations = {}
    passes = 0
    while True:
        groups = defaultdict(set)
        for row in rows:
            first = row[0]
            tests = [
                reduce_row(
                    equations,
                    ids[abs(first)] ^ ids[abs(v)],
                    int((first < 0) != (v < 0)),
                )
                for v in row[1:]
            ]
            pivots, possible = echelon(tests)
            if not possible:
                continue
            # Reduced coefficient rows must depend only on the subspace, independent of sign and row order.
            reduced = {}
            for pivot, (mask, bit) in sorted(pivots.items()):
                reduced[pivot] = reduce_row(reduced, mask, bit)
            axes = tuple(mask for mask, _ in reduced.values())
            label = sum(bit << i for i, (_, bit) in enumerate(reduced.values()))
            groups[axes].add(label)
        new = []
        for axes, bad in groups.items():
            size = 1 << len(axes)
            if size == len(bad):
                return False, {}, (passes, len(equations), 0)
            if size > 2 * len(bad):
                continue
            good = set(range(size)) - bad
            new.extend(
                (pack_xor(mask, axes), bit)
                for mask, bit in affine_equations(good, len(axes))
            )
        if not new:
            break
        refined, ok = echelon([*equations.values(), *new])
        if not ok:
            return False, {}, (passes + 1, len(equations), 0)
        if len(refined) == len(equations):
            break
        equations = refined
        passes += 1
    # Only the span of differences still observed by an excluded flat matters.
    independent, _ = echelon((v, 0) for axes in groups for v in axes)
    axes = tuple(v for v, _ in sorted(independent.values()))
    stats = passes, len(equations), len(axes)
    if 1 << len(axes) > limit:
        return None, {}, stats
    for word in range(1 << len(axes)):
        representative = lift(
            [*equations.values(), *((a, word >> j & 1) for j, a in enumerate(axes))]
        )
        if all(
            sum(
                ((a & representative).bit_count() & 1) << j for j, a in enumerate(local)
            )
            not in bad
            for local, bad in groups.items()
        ):
            return True, {v: int(bool(representative & ids[v])) for v in names}, stats
    return False, {}, stats


def pack_xor(mask, axes):
    # Global forms may overlap, so addition of masks here is exclusive OR.
    value = 0
    while mask:
        low = mask & -mask
        value ^= axes[low.bit_length() - 1]
        mask ^= low
    return value


def degrees(rows):
    incident = defaultdict(list)
    for row in rows:
        for t in row:
            incident[abs(t)].append(row)
    return incident


@dataclass
class Readout:
    answer: object
    values: dict
    eliminated: int
    max_width: int
    live_rows: int
    affine: tuple
    tables: tuple = ()
    minimum: object = None
    balance: tuple = ()


def elimination_root(source, limit, *, exact=False):
    if limit < 1:
        raise ValueError("positive root budget required")
    raw = tuple(tuple(row) for row in source)
    names = {abs(t) for row in raw for t in row}
    rows = {c for row in raw if (c := canonical(row)) is not None}
    steps = []
    peak = len(rows)
    width = max(map(len, rows), default=0)
    affine = (0, 0, 0)

    def finish(ans, values):
        if ans:
            # Variables present solely in a tautology or a vanished pair can be chosen freely.
            missing = names - {pivot for pivot, _ in steps}
            v = dict.fromkeys(missing, 0)
            v.update(values)
            values = restore(v, steps)
            if not all(mixed(row, values) for row in raw):
                raise ArithmeticError("restored spin fails a source row")
        return Readout(ans, values, len(steps), width, peak, affine)

    while True:
        if () in rows:
            return finish(False, {})
        if not rows:
            return finish(True, {})
        incident = degrees(rows)
        order = sorted(incident, key=lambda v: (len(incident[v]), v))
        if len(incident[order[0]]) <= 2:
            # A two-occurrence spin produces at most one row, even across a long interface.
            candidates = order[:1]
        else:
            ans, values, affine = flat_kernel(rows, limit)
            if ans is not None:
                return finish(ans, values)
            candidates = order
        for v in candidates:
            trial, arms = project_one(rows, v)
            if exact or len(trial) <= max(len(raw), limit):
                rows = trial
                steps.append((v, arms))
                peak = max(peak, len(rows))
                width = max(width, max(map(len, rows), default=0))
                break
        else:
            return finish(None, {})


def boundary_rows(boundary, allowed):
    """Encode the entire complement-symmetric table on at most three observed spins."""
    width = len(boundary)
    if width > 3:
        raise ValueError("expected at most three boundary spins")
    full = (1 << width) - 1
    if any((w ^ full) not in allowed for w in allowed):
        raise ArithmeticError("boundary table lost the common colour flip")
    if not allowed:
        return {()}, "empty"
    if len(allowed) == 1 << width:
        return set(), "full"
    if width == 3 and len(allowed) == 6:
        w = min(set(range(8)) - allowed)
        row = canonical(-v if w >> i & 1 else v for i, v in enumerate(boundary))
        return {row}, "signed NAE"
    rows = set()
    for i, j in combinations(range(width), 2):
        relative = {((w >> i) ^ (w >> j)) & 1 for w in allowed}
        if len(relative) == 1:
            # Opposite colours satisfy NAE(x,y); equal colours satisfy NAE(x,-y).
            rows.add(
                canonical((boundary[i], boundary[j] if 1 in relative else -boundary[j]))
            )
    return rows, "signed equalities"


def private_tables(rows, outer, limit):
    private = {abs(t) for row in rows for t in row} - outer
    if not private:
        return None
    graph = {v: set() for v in private}
    for row in rows:
        local = [abs(t) for t in row if abs(t) in private]
        if local:
            anchor = local[0]
            for v in local[1:]:
                graph[anchor].add(v)
                graph[v].add(anchor)
    pieces = components(private, graph, ())
    owner = {v: i for i, piece in enumerate(pieces) for v in piece}
    assigned = [[] for _ in pieces]
    retained = set()
    for row in rows:
        v = next((abs(t) for t in row if abs(t) in private), None)
        if v is None:
            retained.add(row)
        else:
            assigned[owner[v]].append(row)
    tables = []
    for inner, local in zip(pieces, assigned):
        boundary = tuple(sorted({abs(t) for row in local for t in row} - inner))
        if len(boundary) > 3 or (1 << (len(inner) + len(boundary))) > limit:
            return None
        tables.append((boundary, tuple(sorted(inner)), local))
    extensions = []
    for boundary, inner, local in tables:
        names = boundary + inner
        mask = (1 << len(boundary)) - 1
        available = {}
        for w in range(1 << len(names)):
            if (w & mask) in available:
                continue
            values = {v: w >> j & 1 for j, v in enumerate(names)}
            if all(mixed(row, values) for row in local):
                available[w & mask] = w >> len(boundary)
        fields, kind = boundary_rows(boundary, set(available))
        retained.update(fields)
        extensions.append((boundary, inner, available, kind))
    return retained, extensions


def signed_root(source, limit, *, exact=False):
    """Use degree-visible private components, then the exact common-spin elimination field."""
    if limit < 1:
        raise ValueError("positive root budget required")
    raw = tuple(tuple(row) for row in source)
    rows = {c for row in raw if (c := canonical(row)) is not None}
    if () in rows or not rows:
        return elimination_root(raw, limit, exact=exact)
    occurrence = degrees(rows)
    if all(len(row) <= 3 for row in rows) and min(map(len, occurrence.values())) >= 8:
        answer, values, proof = minimum_root(sorted(rows))
        if answer is not None:
            if answer:
                values = {abs(t): values.get(abs(t), 0) for row in raw for t in row}
                if not all(mixed(row, values) for row in raw):
                    raise ArithmeticError("quadratic readback failed an original spin row")
            return Readout(answer, values, 0, max(map(len, rows)), len(rows),
                           (0, 0, 0), minimum=proof)
    if all(len(row) <= 3 for row in rows):
        quartets, covered = find_quartets(rows)
        if quartets:
            equations = exact_rows(rows, quartets, covered)
            answer, values, method = balanced_root(equations, limit)
            if answer is not None:
                if answer:
                    values = {abs(t): values.get(abs(t), 0) for row in raw for t in row}
                    if not all(mixed(row, values) for row in raw):
                        raise ArithmeticError("balanced-quartet readback failed an original spin row")
                return Readout(answer, values, 0, max(map(len, rows)), len(rows),
                               (0, 0, 0), balance=(len(quartets), *method))
    for threshold in sorted({len(factors) for factors in occurrence.values()}):
        outer = {v for v, factors in occurrence.items() if len(factors) > threshold}
        summary = private_tables(rows, outer, limit)
        if summary is None:
            continue
        reduced, tables = summary
        result = elimination_root(reduced, limit, exact=exact)
        if result.answer is None:
            continue
        result.tables = tuple(
            (kind, len(boundary), len(witness)) for boundary, _, witness, kind in tables
        )
        if result.answer:
            values = {abs(t): result.values.get(abs(t), 0) for row in raw for t in row}
            for boundary, inner, witness, kind in tables:
                key = sum(values[v] << j for j, v in enumerate(boundary))
                word = witness[key]
                values.update((v, word >> j & 1) for j, v in enumerate(inner))
            if not all(mixed(row, values) for row in raw):
                raise ArithmeticError(
                    "private table failed to restore a common source word"
                )
            result.values = values
        return result
    return elimination_root(raw, limit, exact=exact)
