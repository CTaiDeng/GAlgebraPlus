"""Exact readback and measurement bounds for explicit binary affine law-space fields."""

import argparse
import json
from pathlib import Path

from pnp_median_frame import echelon, lift, rank, read, reduce_row, vector


def add_tagged(pivots, row, tag):
    """Carry provenance, or a relation, through the same elimination as the physical row."""
    row, tag = reduce_row(pivots, row, tag)
    if row:
        pivots[row.bit_length() - 1] = row, tag
    return row, tag


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def raw_rows(spec):
    names = spec["names"]
    if not isinstance(names, list) or any(not isinstance(v, str) for v in names):
        raise ValueError("names must be a list of physical coordinate labels")
    pos = {v: i for i, v in enumerate(names)}
    if len(pos) != len(names):
        raise ValueError("each physical coordinate needs one name")

    def bits(values):
        if not isinstance(values, list) or any(
            type(v) is not int or v not in (0, 1) for v in values
        ):
            raise ValueError("expected binary coefficients")
        return values

    def mask(terms):
        if not isinstance(terms, list) or any(t not in pos for t in terms):
            raise ValueError("unknown coordinate or invalid linear form")
        result = 0
        for t in terms:
            result ^= 1 << pos[t]
        return result

    rows, labels = [], []
    for i, edge in enumerate(spec.get("transports", [])):
        source, target = edge["source"], edge["target"]
        mask(source)
        mask(target)
        matrix, offset = edge["linear"], bits(edge["offset"])
        if not len(matrix) == len(offset) == len(target):
            raise ValueError("transport target, matrix and offset dimensions differ")
        for j, (v, coeffs, b) in enumerate(zip(target, matrix, offset)):
            if len(bits(coeffs)) != len(source):
                raise ValueError("wrong transport source dimension")
            row = [v] + [u for u, c in zip(source, coeffs) if c]
            rows.append((mask(row), b))
            labels.append(["transport", i, j])
    for key in ("equations", "observations"):
        for i, record in enumerate(spec.get(key, [])):
            rows.append((mask(record["terms"]), bits([record["value"]])[0]))
            labels.append([key, i])
    return (
        names,
        rows,
        labels,
        [mask(c) for c in spec["target"]],
        [mask(d) for d in spec.get("probes", [])],
    )


def null_directions(width, pivots):
    """One homogeneous solution per free coordinate, with zero on all other free coordinates."""
    ordered = sorted(pivots.items())
    for j in range(width):
        if j in pivots:
            continue
        direction = 1 << j
        for i, (row, _) in ordered:
            direction |= ((row & direction).bit_count() % 2) << i
        yield direction


def optimal_combinations(equations, targets, probes):
    combined, intersection = {}, {}
    for i, d in enumerate(probes):
        add_tagged(combined, reduce_row(equations, d)[0], 1 << i)
    ds = len(probes)
    answer = []
    for i, c in enumerate(targets):
        remainder, tag = add_tagged(
            combined, reduce_row(equations, c)[0], 1 << (ds + i)
        )
        if remainder:
            continue
        sensors = tag & ((1 << ds) - 1)
        outputs = tag >> ds
        measure = vector(probes, sensors)
        if not add_tagged(intersection, reduce_row(equations, measure)[0], 0)[0]:
            continue
        remainder, offset = reduce_row(equations, measure ^ vector(targets, outputs))
        if remainder:
            raise ArithmeticError("unreconciled observation in quotient")
        answer.append(
            {
                "probes": list(indices(sensors)),
                "targets": list(indices(outputs)),
                "offset": offset,
            }
        )
    return answer


def solve(spec):
    """Indices in observations and output equations are zero-based; the input contains no hidden state."""
    names, rows, labels, targets, probes = raw_rows(spec)
    pivots, ok = echelon(rows)
    if not ok:
        trace = {}
        rhs = sum(b << i for i, (_, b) in enumerate(rows))
        for i, (a, _) in enumerate(rows):
            rem, tag = add_tagged(trace, a, 1 << i)
            if not rem and (tag & rhs).bit_count() % 2:
                return {
                    "consistent": False,
                    "contradiction": [labels[j] for j in indices(tag)],
                }
        raise ArithmeticError("no original-row contradiction")
    width = len(names)
    base = lift(rows)
    tbase = read(base, targets)
    image, _ = echelon((read(k, targets), 0) for k in null_directions(width, pivots))
    both, _ = echelon([(r, 0) for r, _ in rows] + [(d, 0) for d in probes])
    joint_rows = [row for row, _ in both.values()]
    remaining = rank([*joint_rows, *targets]) - len(both)
    plans = optimal_combinations(pivots, targets, probes)
    if len(plans) + remaining != len(image):
        raise ArithmeticError("instrument count does not match the missing ranks")
    result = {
        "consistent": True,
        "section": [names[i] for i in indices(base)],
        "section_dimension": width - len(pivots),
        "target_origin": list(indices(tbase)),
        "target_directions": [list(indices(row)) for row, _ in image.values()],
        "ambiguity": len(image),
        "ambiguity_after_all_probes": remaining,
        "optimal_joint_measurements": plans,
    }
    if remaining:
        direction = next(k for k in null_directions(width, both) if read(k, targets))
        result["indistinguishable_section"] = [
            names[i] for i in indices(base ^ direction)
        ]
    if "selected" in spec:
        selected = spec["selected"]
        if not isinstance(selected, list) or any(
            type(i) is not int or not 0 <= i < len(probes) for i in selected
        ):
            raise ValueError(
                "selected instruments must be valid zero-based probe indices"
            )
        scope = [r for r, _ in rows] + [probes[i] for i in selected]
        result["ambiguity_after_selected"] = rank([*scope, *targets]) - rank(scope)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "source",
        type=Path,
        help="JSON field, original equations, observations and target",
    )
    args = parser.parse_args()
    print(
        json.dumps(
            solve(json.loads(args.source.read_text(encoding="utf-8"))),
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
