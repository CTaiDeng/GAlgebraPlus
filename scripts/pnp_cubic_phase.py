"""Contract the signed cubic phase of a raw width-three formula over its binary exterior fields."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import sys

from pnp_median_frame import dimacs, echelon
from pnp_separator_blocks import strip


@dataclass(frozen=True)
class Phase:
    widths: tuple
    terms: tuple


def bounded_occurrences(rows, frame=False):
    """One new source bit per slot; directed implications identify copies around each cycle."""
    slots = defaultdict(list)
    triples = []
    for clause in rows:
        physical = []
        for literal in (*clause, *([clause[-1]] * (3 - len(clause)))):
            copy = 3 * len(triples) + len(physical) + 1
            slots[abs(literal)].append(copy)
            physical.append(copy if literal > 0 else -copy)
        triples.append(tuple(physical))

    successor = {}
    last = 3 * len(triples)
    connectors = []
    for cycle in slots.values():
        if frame:
            last += 1
            cycle.append(last)
            connectors.append(last)
        if len(cycle) > 1:
            successor.update(zip(cycle, cycle[1:] + cycle[:1]))
    result = []
    for clause in triples:
        result.append(clause)
        for literal in clause:
            v = abs(literal)
            if v in successor:
                result.append((-v, successor[v]))
    if frame:
        result.extend((-v, successor[v]) for v in connectors)
        side = max(4, isqrt(len(triples)) + 1)
        side += side % 2
        cells = side * side
        for i, v in enumerate(connectors):
            result.append((v, last + 1 + i))
        for i in range(cells):
            row, col = divmod(i, side)
            horizontal = last + 1 + i
            west = last + 1 + row * side + (col - 1) % side
            vertical = last + 1 + cells + i
            south = last + 1 + cells + ((row - 1) % side) * side + col
            rung = last + 1 + 2 * cells + i
            result.extend(((horizontal, -west, rung), (vertical, -south, -rung)))
    return result


def source_rows(raw):
    rows = [tuple(row) for row in raw]
    if any(len(row) > 3 or any(v == 0 for v in row) for row in rows):
        raise ValueError("expected at most three nonzero literals per row")
    if any(not row for row in rows):
        return [(1,), (-1,)]
    return rows


def compile_phase(raw, bounded=False, frame=False):
    """Return the phase and exponent for the model count of the encoded rows."""
    rows = source_rows(raw)
    if bounded or frame:
        rows = bounded_occurrences(rows, frame)

    last_occurrence = {}
    terms, widths = [], []
    offset = power = 0
    for clause in rows:
        size = len(clause)
        positions = list(range(offset, offset + size))
        next_bit = offset + size
        if size == 3:
            a, b, c = positions
            p, h, q = range(next_bit, next_bit + 3)
            next_bit += 3
            terms.extend(((p, a, b), (q, h, c), (p, h)))
            power += 2
        else:
            p = next_bit
            next_bit += 1
            terms.append((p, *positions))
            power += 1
        for literal, position in zip(clause, positions):
            name, polarity = abs(literal), literal > 0
            if name in last_occurrence:
                previous, previous_polarity = last_occurrence[name]
                wire = next_bit
                next_bit += 1
                terms.extend(((wire, previous), (wire, position)))
                if polarity != previous_polarity:
                    terms.append((wire,))
                power += 1
            last_occurrence[name] = position, polarity
        widths.append(next_bit - offset)
        offset = next_bit

    return Phase(tuple(widths), tuple(terms)), power


def contract(phase, limit):
    """Sum the signed weights of each attainable exterior field; None denotes a budget overrun."""
    if limit < 1 or any(not 1 <= size <= 9 for size in phase.widths):
        raise ValueError("expected a positive state cap and blocks of one to nine bits")
    owner, starts, local = [], [], []
    for i, width in enumerate(phase.widths):
        starts.append(len(owner))
        owner.extend([i] * width)
        local.append([])
    exterior = [0] * len(owner)
    constant = 1
    for term in phase.terms:
        if not term:
            constant = -constant
            continue
        if len(term) > 3 or any(not 0 <= i < len(owner) for i in term):
            raise ValueError("invalid phase monomial")
        variables = sorted(set(term))
        head, tail = variables[0], variables[-1]
        block = owner[head]
        if block == owner[tail]:
            local[block].append(sum(1 << (v - starts[block]) for v in variables))
        elif len(variables) == 2:
            exterior[head] ^= 1 << tail
        else:
            raise ValueError("cubic terms must lie in one block")

    table, peak = {0: constant}, 1
    for start, width, masks in zip(starts, phase.widths, local):
        end = start + width
        local_mask = (1 << width) - 1
        parity = [bin(word).count("1") % 2 for word in range(1 << width)]
        words = []
        for word in range(1 << width):
            shift = 0
            for i in range(width):
                if word >> i & 1:
                    shift ^= exterior[start + i]
            odd = sum((word & mask) == mask for mask in masks) % 2
            words.append((shift, -1 if odd else 1))
        cache = {}
        next_table = defaultdict(int)
        for field, weight in table.items():
            incoming = (field >> start) & local_mask
            if incoming not in cache:
                counts = defaultdict(int)
                for word, (shift, sign) in enumerate(words):
                    counts[shift] += -sign if parity[word & incoming] else sign
                cache[incoming] = [(shift, value) for shift, value in counts.items() if value]
            rest = (field >> end) << end
            for shift, value in cache[incoming]:
                next_table[rest ^ shift] += weight * value
        table = {key: value for key, value in next_table.items() if value}
        peak = max(peak, len(table))
        if len(table) > limit:
            return None, peak
        if not table:
            return 0, peak
    return table[0], peak


def frontier_order(rows):
    """Choose a row order from the source incidence, before building the occurrence paths."""
    supports = [frozenset(map(abs, row)) for row in rows]
    remaining = Counter(v for names in supports for v in names)
    available = set(range(len(rows)))
    live = set()
    order = []
    while available:
        def cost(i):
            names = supports[i]
            opened = sum(v not in live and remaining[v] > 1 for v in names)
            closed = sum(v in live and remaining[v] == 1 for v in names)
            return opened - closed, -len(names & live), i
        i = min(available, key=cost)
        order.append(rows[i])
        available.remove(i)
        for v in supports[i]:
            remaining[v] -= 1
            if remaining[v]:
                live.add(v)
            else:
                live.discard(v)
    return order


def count_in_order(raw, bounded, limit):
    phase, power = compile_phase(raw, bounded)
    value, peak = contract(phase, limit)
    if value is None:
        ordered = frontier_order(raw)
        if ordered != raw:
            phase, power = compile_phase(ordered, bounded)
            value, peak = contract(phase, limit)
    if value is None:
        return None, peak
    count, remainder = divmod(value, 1 << power)
    if remainder or count < 0:
        raise ArithmeticError("phase root failed the source normalization")
    return count, peak


def implication_quotient(rows):
    """Read signed equivalences of binary clauses and account for disappearing free classes."""
    names = {abs(v) for row in rows for v in row}
    forward, backward = defaultdict(list), defaultdict(list)
    for row in rows:
        if 1 <= len(row) <= 2:
            a, b = row[0], row[-1]
            for u, v in ((-a, b), (-b, a)):
                forward[u].append(v)
                backward[v].append(u)

    def reachable(start, graph):
        seen, pending = {start}, [start]
        while pending:
            for v in graph.get(pending.pop(), ()):
                if v not in seen:
                    seen.add(v)
                    pending.append(v)
        return seen

    representatives = {}
    for v in sorted(names):
        if v in representatives:
            continue
        group = reachable(v, forward) & reachable(v, backward)
        if -v in group:
            return [()], 0
        anchor = min(group, key=abs)
        for j in group:
            representatives[j], representatives[-j] = anchor, -anchor
    result = []
    used = set()
    for row in rows:
        mapped = tuple(dict.fromkeys(representatives[v] for v in row))
        if any(-v in mapped for v in mapped):
            continue
        result.append(mapped)
        used.update(map(abs, mapped))
    classes = {abs(v) for v in representatives.values()}
    return result, len(classes - used)


def affine_count(rows):
    """Replace each complete local affine relation by its parity equations."""
    names = sorted({abs(t) for row in rows for t in row})
    columns = {name: 1 << i for i, name in enumerate(names)}
    groups = defaultdict(set)
    for row in rows:
        if any(-t in row for t in row):
            continue
        support = tuple(sorted({abs(t) for t in row}))
        forbidden = sum(1 << i for i, v in enumerate(support) if -v in row)
        groups[support].add(forbidden)
    equations = []
    for support, forbidden in groups.items():
        width = len(support)
        allowed = [v for v in range(1 << width) if v not in forbidden]
        if not allowed:
            return 0
        local = []
        for mask in range(1, 1 << width):
            values = {bin(mask & v).count("1") % 2 for v in allowed}
            if len(values) == 1:
                local.append((mask, values.pop()))
        basis, _ = echelon(local)
        if len(allowed) != 1 << (width - len(basis)):
            return None
        for mask, rhs in basis.values():
            lifted = sum(columns[v] for i, v in enumerate(support) if mask >> i & 1)
            equations.append((lifted, rhs))
    pivots, consistent = echelon(equations)
    return (1 << (len(names) - len(pivots))) if consistent else 0


def solve(raw, bounded=False, limit=None):
    raw = source_rows(list(raw))
    if limit is None:
        limit = max(128, 8 * (1 + len(raw) + sum(map(len, raw))))
    count, peak = count_in_order(raw, bounded, limit)
    if count is not None:
        return count, peak
    rows = bounded_occurrences(raw) if bounded else raw
    reduced, free = implication_quotient(rows)
    if reduced != rows:
        count, peak = count_in_order(reduced, False, limit)
    if count is None:
        count = affine_count(reduced)
    return (None if count is None else count << free), peak


def decide(raw):
    """Ignore counts only on a certified self-satisfying partial assignment."""
    residual = source_rows(list(raw))
    for bit in (1, 0):
        guess = {abs(t): bit for row in residual for t in row}
        residual, _ = strip(residual, guess)
    count, peak = solve(residual)
    return (None if count is None else bool(count)), peak


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--bounded-wires", action="store_true",
                        help="compile through occurrence copies with at most five vertices per quadratic path")
    parser.add_argument("--connected-frame", action="store_true",
                        help="decide the equivalent connected short-path formula using only its root")
    args = parser.parse_args()
    raw = dimacs(args.source)
    if args.connected_frame:
        framed = bounded_occurrences(source_rows(raw), frame=True)
        answer, _ = decide(framed)
        print({None: "UNRESOLVED", True: "SAT", False: "UNSAT"}[answer])
        return
    count, _ = solve(raw, args.bounded_wires)
    if count is None:
        print("UNRESOLVED")
    else:
        print("SAT" if count else "UNSAT")
        print(f"models on occurring variables: {count}")


if __name__ == "__main__":
    main()
