"""Squared minimax L2 error for a finite table of vector targets and noisy reports."""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from gpde_observation_radius import coordinates, distance, rational


def difference(left, right):
    return tuple(x - y for x, y in zip(left, right, strict=True))


def dot(left, right):
    return sum((x * y for x, y in zip(left, right, strict=True)), Fraction(0))


def affine_rank(targets):
    if not targets:
        return 0
    basis = {}
    for t in targets[1:]:
        v = difference(t, targets[0])
        for j in sorted(basis):
            if v[j]:
                v = tuple(a - v[j] * b for a, b in zip(v, basis[j]))
        j = next((j for j, a in enumerate(v) if a), None)
        if j is not None:
            basis[j] = tuple(a / v[j] for a in v)
    return len(basis)


def contact_ball(targets):
    """An independent support with nonnegative barycentric centre certifies its ball."""
    origin = targets[0]
    directions = [difference(t, origin) for t in targets[1:]]
    gram = [[dot(a, b) for b in directions] for a in directions]
    rows = [r + [r[j] / 2] for j, r in enumerate(gram)]
    for i in range(len(rows)):
        # Independent columns give a positive definite Gram matrix and positive pivots.
        pivot = rows[i][i]
        if not pivot:
            return None
        rows[i] = [z / pivot for z in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [a - row[i] * b for a, b in zip(row, rows[i])]
    coeffs = [r[-1] for r in rows]
    weights = [1 - sum(coeffs), *coeffs]
    if min(weights) < 0:
        return None
    offset = tuple(
        sum(w * d[j] for w, d in zip(coeffs, directions)) for j in range(len(origin))
    )
    centre = tuple(x + y for x, y in zip(origin, offset))
    return dot(offset, offset), centre, weights


def common_report(probes, epsilon, allowed):
    if allowed is not None:
        return next(
            (y for y in allowed if all(distance(y, p) <= epsilon for p in probes)), None
        )
    intervals = [(max(a) - epsilon, min(a) + epsilon) for a in zip(*probes)]
    if any(low > high for low, high in intervals):
        return None
    return tuple((low + high) / 2 for low, high in intervals)


def read_problem(spec):
    epsilon = rational(spec["epsilon"])
    if epsilon < 0:
        raise ValueError("negative noise bound")
    rows = [
        (r["id"], coordinates(r["q"]), coordinates(r["value"])) for r in spec["states"]
    ]
    if any(not isinstance(i, str) for i, _, _ in rows) or len(
        {r[0] for r in rows}
    ) != len(rows):
        raise ValueError("state labels must be distinct strings")
    widths = {(len(q), len(t)) for _, q, t in rows}
    if len(widths) > 1:
        raise ValueError("inconsistent probe or target dimensions")
    allowed = None
    if "allowed_reports" in spec:
        allowed = sorted({coordinates(p) for p in spec["allowed_reports"]})
        if rows and any(len(y) != len(rows[0][1]) for y in allowed):
            raise ValueError("inconsistent report dimensions")
    return rows, epsilon, allowed


def solve(spec, order=None):
    rows, epsilon, allowed = read_problem(spec)
    if order is not None and (type(order) is not int or order < 2):
        raise ValueError("supply an integer order of at least two")
    rows = [r for r in rows if common_report([r[1]], epsilon, allowed) is not None]
    if not rows:
        return {"reachable": False}
    h = affine_rank([r[2] for r in rows])
    k = h + 1 if order is None else min(order, h + 1)
    best = None
    for size in range(1, k + 1):
        for subset in combinations(rows, size):
            report = common_report([r[1] for r in subset], epsilon, allowed)
            if report is None:
                continue
            ball = contact_ball([r[2] for r in subset])
            if ball is not None and (best is None or ball[0] > best[0]):
                radius, centre, weights = ball
                best = (radius, centre, weights, report, [r[0] for r in subset])
    lower, centre, weights, report, ids = best
    upper = lower if k == h + 1 else lower * Fraction(k * h, (k - 1) * (h + 1))
    return dict(
        reachable=True,
        affine_dimension=h,
        order=k,
        lower_squared=str(lower),
        upper_squared=str(upper),
        exact=lower == upper,
        witness_report=list(map(str, report)),
        support=ids,
        weights=list(map(str, weights)),
        support_center=list(map(str, centre)),
    )


def decode(spec, relative):
    """For one received report return an actual centre and independently checkable bounds."""
    rows, epsilon, allowed = read_problem(spec)
    relative = rational(relative)
    if relative <= 0:
        raise ValueError("relative tolerance must be positive")
    if "received" not in spec:
        raise ValueError("local decoding requires a received report")
    y = coordinates(spec["received"])
    if allowed is not None and y not in allowed:
        raise ValueError("received value outside the allowed report set")
    active = [(name, t) for name, q, t in rows if distance(q, y) <= epsilon]
    if not active:
        return {"received_reachable": False}
    weights = {0: Fraction(1)}
    centre = active[0][1]
    variance = Fraction(0)
    step = relative / (2 * (1 + relative))
    steps = 0
    while True:
        distances = []
        for _, target in active:
            offset = difference(target, centre)
            distances.append(dot(offset, offset))
        far = max(range(len(active)), key=distances.__getitem__)
        upper = distances[far]
        if upper <= (1 + relative) * variance:
            break
        keep = 1 - step
        variance = keep * variance + step * keep * upper
        centre = tuple(keep * x + step * t for x, t in zip(centre, active[far][1]))
        weights = {i: keep * w for i, w in weights.items()}
        weights[far] = weights.get(far, Fraction(0)) + step
        steps += 1
    return dict(
        received_reachable=True,
        estimate=list(map(str, centre)),
        lower_squared=str(variance),
        upper_squared=str(upper),
        updates=steps,
        support=[active[i][0] for i in weights],
        weights=list(map(str, weights.values())),
    )


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--order", type=int, help="maximum contact support size (default: exact)"
    )
    mode.add_argument(
        "--local-relative",
        metavar="ETA",
        help="decode the received report to a certified relative squared error",
    )
    args = parser.parse_args()
    spec = json.loads(args.source.read_text(encoding="utf8"), parse_float=Decimal)
    result = (
        decode(spec, args.local_relative)
        if args.local_relative is not None
        else solve(spec, args.order)
    )
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
