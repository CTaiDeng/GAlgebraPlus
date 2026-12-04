"""Deterministic candidate generation and exact Boolean spin-energy lower certificates."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Minimum:
    candidate: tuple
    violations: int
    certified_rank: int | None
    cut: tuple = ()


def positive_semidefinite_rank(matrix):
    """Fraction-free Schur complements, including zero rows in singular PSD matrices."""
    a = [row[:] for row in matrix]
    previous = 1
    rank = 0
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot < 0:
            return None
        if not pivot:
            if any(a[k][j] for j in range(k + 1, len(a))):
                return None
            continue
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                value, remainder = divmod(pivot * a[i][j] - a[i][k] * a[k][j], previous)
                if remainder:
                    raise ArithmeticError("inexact symmetric elimination")
                a[i][j] = a[j][i] = value
        previous = pivot
        rank += 1
    return rank


def couplings(rows):
    names = sorted({abs(t) for row in rows for t in row})
    at = {v: i for i, v in enumerate(names)}
    W = [{} for _ in names]
    for row in rows:
        if len(row) not in (2, 3) or len({abs(t) for t in row}) != len(row) or 0 in row:
            raise ValueError("expected normalized signed binary or ternary rows")
        scale = 2 if len(row) == 2 else 1
        for a, b in combinations(row, 2):
            i, j = at[abs(a)], at[abs(b)]
            weight = W[i].get(j, 0) + (scale if (a < 0) != (b < 0) else -scale)
            if weight:
                W[i][j] = W[j][i] = weight
            else:
                W[i].pop(j, None)
                W[j].pop(i, None)
    return names, W


def gap_matrix(W, spins):
    """Drop the last coordinate. The full switched Laplacian has row sums zero."""
    size = len(W) - 1
    reduced = [[0] * size for _ in range(size)]
    for i in range(size):
        diag = 0
        for j, w in W[i].items():
            signed = w * spins[i] * spins[j]
            diag += signed
            if j < size:
                reduced[i][j] -= signed
        reduced[i][i] += diag
    return reduced


def candidate_words(W):
    yield (1,) * len(W)
    for neighbours in W:
        current = tuple(-1 if neighbours.get(j, 0) < 0 else 1 for j in range(len(W)))
        for _ in range(8):
            yield current
            nxt = tuple(
                -1 if sum(w * current[j] for j, w in row.items()) < 0 else 1
                for row in W
            )
            if nxt == current:
                break
            current = nxt


def cut_certificate(matrix, names):
    """Repair an indefinite gap by a pair contrast whose Boolean squared value is at most four."""
    size = len(matrix)
    scaled = [[4 * x for x in row] for row in matrix]
    for i, j in combinations(range(len(names)), 2):
        scaled[i][i] += 7
        if j < size:
            scaled[j][j] += 7
            scaled[i][j] -= 7
            scaled[j][i] -= 7
        rank = positive_semidefinite_rank(scaled)
        if rank is not None:
            return rank, (names[i], names[j])
        scaled[i][i] -= 7
        if j < size:
            scaled[j][j] -= 7
            scaled[i][j] += 7
            scaled[j][i] += 7
    return None, ()


def minimum_root(rows):
    """Return a verified model or positive minimum. Missing certification is an undecided result."""
    rows = tuple(rows)
    names, W = couplings(rows)
    if not names:
        return True, {}, Minimum((), 0, None)
    target = sum(4 if len(row) == 2 else 2 for row in rows)
    best = len(rows) + 1
    for s in candidate_words(W):
        energy = sum(s[i] * w * s[j] for i, row in enumerate(W) for j, w in row.items())
        misses, remainder = divmod(target - energy, 8)
        if remainder or misses < 0:
            raise ArithmeticError("spin energy is not an integral violation count")
        if misses >= best:
            continue
        best = misses
        values = {v: int(s[i] < 0) for i, v in enumerate(names)}
        actual = sum(len({values[abs(t)] ^ (t < 0) for t in row}) == 1 for row in rows)
        if actual != misses:
            raise ArithmeticError(
                "source violation count disagrees with the quadratic form"
            )
        candidate = tuple(-v if values[v] else v for v in names)
        if not misses:
            return True, values, Minimum(candidate, 0, None)
        rank = positive_semidefinite_rank(gap_matrix(W, s))
        if rank is not None:
            return False, {}, Minimum(candidate, misses, rank)
        best_spins, best_candidate = s, candidate
    rank, cut = cut_certificate(gap_matrix(W, best_spins), names)
    if rank is not None:
        return False, {}, Minimum(best_candidate, best, rank, cut)
    return None, {}, None


def paired_source(raw, *, dense_only=False):
    """Read exact complementary clause packets and independently certify their connected components."""
    from collections import Counter, defaultdict
    from pnp_nae_energy import packets
    from pnp_phase_system import components

    raw = tuple(map(tuple, raw))
    if any(len(row) > 3 for row in raw):
        return None, None, ()
    rows = packets(raw)
    if rows is None:
        return None, None, ()
    if () in rows:
        return False, None, ()
    graph = defaultdict(set)
    for row in rows:
        for u, v in combinations(map(abs, row), 2):
            graph[u].add(v)
            graph[v].add(u)
    owner = {v: i for i, part in enumerate(components(graph, graph, ())) for v in part}
    groups = defaultdict(list)
    for row in rows:
        groups[owner[abs(row[0])]].append(row)
    values = {}
    pending = False
    proofs = []
    for group in groups.values():
        if (
            dense_only
            and min(Counter(abs(t) for row in group for t in row).values()) < 8
        ):
            pending = True
            continue
        answer, local, proof = minimum_root(group)
        if answer is False:
            return False, None, (proof,)
        if answer is None:
            pending = True
        else:
            values.update(local)
            proofs.append(proof)
    if pending:
        return None, None, ()
    names = sorted({abs(t) for row in raw for t in row})
    word = tuple(v if values.get(v, 0) else -v for v in names)
    chosen = set(word)
    if not all(chosen.intersection(row) for row in raw):
        raise ArithmeticError("component energy readback failed an original clause")
    return True, word, tuple(proofs)
