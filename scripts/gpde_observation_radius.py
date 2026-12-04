"""Minimax error for an explicit finite table of scalar readouts with bounded observation noise."""

import argparse
import json
from decimal import Decimal
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path


def rational(value):
    if not isinstance(value, (int, str, Decimal, Fraction)) or isinstance(value, bool):
        raise ValueError("use an integer, decimal literal, or rational string")
    return Fraction(value)


def distance(x, y):
    if len(x) != len(y):
        raise ValueError("inconsistent observation dimensions")
    return max((abs(a - b) for a, b in zip(x, y)), default=Fraction(0))


def coordinates(values):
    if not isinstance(values, (list, tuple)):
        raise ValueError("expected a list of observation coordinates")
    return tuple(map(rational, values))


def solve(spec):
    eps = rational(spec["epsilon"])
    if eps < 0:
        raise ValueError("negative noise bound")
    rows = [
        (r["id"], coordinates(r["q"]), rational(r["value"])) for r in spec["states"]
    ]
    if any(not isinstance(key, str) for key, _, _ in rows) or len(
        {r[0] for r in rows}
    ) != len(rows):
        raise ValueError("state labels must be distinct strings")
    width = len(rows[0][1]) if rows else None

    def point(values):
        q = coordinates(values)
        if width is not None and len(q) != width:
            raise ValueError("inconsistent observation dimensions")
        return q

    if any(len(q) != width for _, q, _ in rows):
        raise ValueError("inconsistent observation dimensions")

    def fibre(y):
        active = [r for r in rows if distance(r[1], y) <= eps]
        if not active:
            return None
        return min(active, key=lambda r: r[2]), max(active, key=lambda r: r[2])

    allowed = None
    if "allowed_reports" in spec:
        allowed = {point(v) for v in spec["allowed_reports"]}

    def candidates():
        if allowed is not None:
            for y in sorted(allowed):
                ends = fibre(y)
                if ends is not None:
                    yield y, ends[0], ends[1]
        else:
            for lo, hi in combinations_with_replacement(rows, 2):
                if distance(lo[1], hi[1]) <= 2 * eps:
                    y = tuple((a + b) / 2 for a, b in zip(lo[1], hi[1]))
                    if lo[2] <= hi[2]:
                        yield y, lo, hi
                    else:
                        yield y, hi, lo

    best = max(candidates(), key=lambda item: item[2][2] - item[1][2], default=None)
    result = {"reachable": best is not None}
    if best is not None:
        y, lo, hi = best
        result.update(
            radius=str((hi[2] - lo[2]) / 2),
            witness_report=list(map(str, y)),
            witness_states=[lo[0], hi[0]],
        )
    if "received" in spec:
        y = point(spec["received"])
        if allowed is not None and y not in allowed:
            raise ValueError("received value outside the allowed report set")
        ends = fibre(y)
        result["received_reachable"] = ends is not None
        if ends is not None:
            lo, hi = ends[0][2], ends[1][2]
            result.update(interval=[str(lo), str(hi)], estimate=str((lo + hi) / 2))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    spec = json.loads(args.source.read_text(encoding="utf8"), parse_float=Decimal)
    print(json.dumps(solve(spec), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
