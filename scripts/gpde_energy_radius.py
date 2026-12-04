"""Hilbert-energy noise: finite source libraries and Dirichlet-Poisson spectral recovery."""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

from gpde_joint_radius import affine_rank, contact_ball, difference, dot, read_problem
from gpde_observation_radius import coordinates, rational


def squared(x, y):
    delta = difference(x, y)
    return dot(delta, delta)


def linear(matrix, rhs):
    """Exact elimination for a symmetric positive definite Gram matrix; reject dependence."""
    rows = [[Q(c) for c in row] + [Q(b)] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(len(rows)):
        if not rows[j][j]:
            return None
        pivot = rows[j][j]
        rows[j] = [v / pivot for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [a - row[j] * b for a, b in zip(row, rows[j])]
    return [row[-1] for row in rows]


def power_center(points, offsets):
    """Minimize max_i (squared distance minus offset_i); return a contact certificate."""
    if not points:
        raise ValueError("a power centre requires a nonempty finite set")
    for count in range(1, affine_rank(points) + 2):
        for ids in combinations(range(len(points)), count):
            first = ids[0]
            origin = points[first]
            vectors = [difference(points[i], origin) for i in ids[1:]]
            gram = [[dot(u, v) for v in vectors] for u in vectors]
            rhs = [
                (g[j] + offsets[first] - offsets[i]) / 2
                for j, (g, i) in enumerate(zip(gram, ids[1:]))
            ]
            tail = linear(gram, rhs)
            if tail is None:
                continue
            weights = [1 - sum(tail), *tail]
            if min(weights) < 0:
                continue
            center = tuple(
                sum(w * points[i][j] for w, i in zip(weights, ids))
                for j in range(len(origin))
            )
            value = squared(center, origin) - offsets[first]
            if all(
                squared(center, t) - off <= value for t, off in zip(points, offsets)
            ):
                return center, value, ids, weights
    raise ArithmeticError("no active affinely independent support")


def stability(rows):
    kappa, pair = Q(0), None
    for (left, p, t), (right, q, s) in combinations(rows, 2):
        obs, target = squared(p, q), squared(t, s)
        if not obs and target:
            return None, [left, right]
        if obs and target / obs > kappa:
            kappa, pair = target / obs, [left, right]
    return kappa, pair


def finite(spec):
    rows, _, allowed = read_problem(dict(spec, epsilon=0))
    if allowed is not None:
        raise ValueError("this protocol allows every Hilbert report")
    if not rows:
        return {"reachable": False}
    kappa, pair = stability(rows)
    answer = dict(
        reachable=True,
        stability_squared=str(kappa) if kappa is not None else "infinite",
        stability_pair=pair,
    )
    if "received" in spec and kappa is not None:
        y = coordinates(spec["received"])
        offs = [kappa * squared(q, y) for _, q, _ in rows]
        ctr, slack, ids, weights = power_center([t for _, _, t in rows], offs)
        answer.update(
            estimate=list(map(str, ctr)),
            max_squared_excess=str(slack),
            decoder_support=[rows[i][0] for i in ids],
            decoder_weights=list(map(str, weights)),
        )
    if "noise_squared" not in spec:
        return answer
    b = rational(spec["noise_squared"])
    if b < 0:
        raise ValueError("negative energy budget")
    h = affine_rank([t for _, _, t in rows])
    best = None
    for size in range(1, h + 2):
        for subset in combinations(rows, size):
            targets = [t for _, _, t in subset]
            target = contact_ball(targets)
            if target is None or (best is not None and target[0] <= best[0]):
                continue
            obs = [q for _, q, _ in subset]
            ctr, energy, _, _ = power_center(obs, [Q(0)] * size)
            if energy <= b:
                best = (target[0], ctr, [r[0] for r in subset], target[2])
    value, report, labels, weights = best
    answer.update(
        worst_squared=str(value),
        witness_report=list(map(str, report)),
        worst_support=labels,
        worst_weights=list(map(str, weights)),
    )
    return answer


def dirichlet(spec):
    """Unit L2 or H01 source ball; use all gradient modes or the first M."""
    b = rational(spec["noise_squared"])
    s = spec.get("regularity", 1)
    m = spec.get("modes")
    if b < 0 or type(s) is not int or s not in (0, 1):
        raise ValueError("expected a nonnegative energy and regularity 0 or 1")
    if m is not None and (type(m) is not int or m < 0):
        raise ValueError("mode count must be nonnegative")
    # Masses below spend the original source prior, so a mass t at j means
    # |f_j|^2=t/j^(2s). Opposite signs produce the same zero report.
    mode = "regularized"
    lam = mu = Q(0)
    if not b and m is None:
        value, masses, mode = Q(0), {}, "inverse"
    elif not s:
        if m is None:
            j = isqrt(b.denominator // b.numerator)
            if j * j * b < 1:
                j += 1
        else:
            j = m + 1
        value, lam, masses = Q(1), Q(1), {max(j, 1): Q(1)}
    elif m == 0 or b >= 1:
        value, lam, masses = Q(1), Q(1), {1: Q(1)}
    else:
        pivot = None
        if m is not None:
            end = (m + 1) ** 2
            near = isqrt(end // 2)
            pivot = max(
                {max(1, min(m, j)) for j in (near, near + 1)},
                key=lambda j: (j * j * (end - j * j), j),
            )
        if pivot is not None and b * pivot**4 <= 1:
            p = pivot**2
            lam, mu = Q(1, end), p * (1 - Q(p, end))
            share = b * p**2
            masses = {pivot: share, m + 1: 1 - share}
        else:
            j = isqrt(isqrt(b.denominator // b.numerator))
            p, q = j**2, (j + 1) ** 2
            lam, mu = Q(1, p + q), Q(p * q, p + q)
            share = (b - Q(1, q * q)) / (Q(1, p * p) - Q(1, q * q))
            masses = {j: share, j + 1: 1 - share}
        value = lam + mu * b
    ans = dict(
        worst_squared=str(value),
        prior_masses={str(j): str(t) for j, t in masses.items() if t},
        decoder=mode,
        prior_multiplier=str(lam),
        noise_multiplier=str(mu),
    )
    if "received_modes" in spec:
        estimated = {}
        for token, x in spec["received_modes"].items():
            j = int(token)
            if str(j) != token or j < 1 or (m is not None and j > m):
                raise ValueError("received gradient mode outside this protocol")
            val = rational(x)
            coef = (
                j * val
                if mode == "inverse"
                else mu * j * val / (lam * j ** (2 * s + 2) + mu)
            )
            if coef:
                estimated[token] = str(coef)
        ans["estimated_source_modes"] = estimated
    if "target_squared" in spec:
        tol = rational(spec["target_squared"])
        if tol < 0:
            raise ValueError("negative squared recovery tolerance")
        full = Q(dirichlet({"noise_squared": b, "regularity": s})["worst_squared"])
        ans["full_can_meet"] = full <= tol
        if tol >= 1:
            least = 0
        elif full > tol or s == 0 or tol == 0:
            least = None
        else:

            def meets(limit):
                result = dirichlet(
                    {"noise_squared": b, "regularity": s, "modes": limit}
                )
                return Q(result["worst_squared"]) <= tol

            lower, upper = 0, 1
            while not meets(upper):
                lower, upper = upper, 2 * upper
            while upper - lower > 1:
                mid = (lower + upper) // 2
                if meets(mid):
                    upper = mid
                else:
                    lower = mid
            least = upper
        ans["minimum_modes"] = least
    return ans


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    spec = json.loads(args.source.read_text(encoding="utf8"), parse_float=Decimal)
    kind = spec.get("problem", "library")
    if kind not in ("library", "dirichlet"):
        parser.error("choose library or dirichlet")
    print(
        json.dumps(
            dirichlet(spec) if kind == "dirichlet" else finite(spec),
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
