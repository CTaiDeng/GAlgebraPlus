"""Recognize balanced signed quartets in ternary NAE rows and solve their quota equations."""

from collections import Counter, defaultdict
from itertools import combinations
from pnp_median_frame import echelon
from pnp_observation_matching import matching_quotas
from pnp_spin_gram import balanced, linear_root


def orientation(terms):
    row = tuple(sorted(terms, key=abs))
    return row if row[0] > 0 else tuple(-t for t in row)


def find_quartets(rows):
    """Each new four-site law is witnessed by four actual ternary input facets."""
    buckets = defaultdict(list)
    for row in rows:
        if len(row) != 3:
            continue
        for i, j in combinations(range(3), 2):
            a, b = row[i], row[j]
            flip = 1 if a > 0 else -1
            buckets[(flip * a, flip * b)].append(flip * row[3 - i - j])
    quartets = set()
    for pair, arms in buckets.items():
        for c, d in combinations(arms, 2):
            if abs(c) == abs(d):
                continue
            q = orientation((*pair, c, d))
            if q not in quartets and all(
                orientation(t) in rows for t in combinations(q, 3)
            ):
                quartets.add(q)
    covered = {orientation(t) for q in quartets for t in combinations(q, 3)}
    return sorted(quartets), covered


def exact_rows(rows, quartets, covered):
    next_name = max((abs(t) for row in rows for t in row), default=0) + 1
    equations = list(quartets)
    for row in sorted(rows - covered):
        if len(row) == 2:
            equations.append(row)
        elif len(row) == 3:
            equations.append((*row, next_name))
            next_name += 1
        else:
            raise ValueError("expected normalized pairs or triples")
    return equations


def balanced_root(equations, limit):
    """Two-sided readback by parity, a bounded set of high-occurrence bits, or real nullity."""
    equations = tuple(map(tuple, equations))
    if limit < 1:
        raise ValueError("positive root budget required")
    if any(len(row) not in (2, 4) or 0 in row for row in equations):
        raise ValueError("expected signed pairs or quartets")
    counts = Counter(abs(t) for row in equations for t in row)
    names = sorted(counts)
    index = {v: 1 << i for i, v in enumerate(names)}
    parity = []
    for row in equations:
        mask = 0
        for t in row:
            mask ^= index[abs(t)]
        parity.append((mask, (len(row) // 2 + sum(t < 0 for t in row)) % 2))
    _, possible = echelon(parity)
    heavy = [v for v in names if counts[v] > 2]
    if not possible:
        return False, {}, ("parity", len(heavy))
    # The common Boolean flip lets one high-occurrence spin be fixed.
    if (1 << max(0, len(heavy) - 1)) <= limit:
        sites = [[(abs(t), t < 0) for t in row] for row in equations]
        quotas = [len(s) // 2 for s in sites]
        for word in range(1 << max(0, len(heavy) - 1)):
            pins = {v: (word >> i) & 1 for i, v in enumerate(heavy)}
            selected = matching_quotas(sites, pins, quotas)
            if selected is None:
                continue
            values = dict(pins)
            for row, positions in zip(sites, selected):
                for j, (v, flip) in enumerate(row):
                    bit = int(j in positions) ^ flip
                    if values.setdefault(v, bit) != bit:
                        raise ArithmeticError(
                            "matching returned incompatible port values"
                        )
            if not all(balanced(values, row) for row in equations):
                raise ArithmeticError("a matched word fails its row quota")
            return True, values, ("matching", len(heavy))
        return False, {}, ("matching", len(heavy))
    answer, values, dimension = linear_root(equations, limit)
    return answer, values, ("real kernel", dimension)
