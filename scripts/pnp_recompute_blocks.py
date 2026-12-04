"""Recompute the shared-variable graph after fixing original variables exactly."""
import argparse
from pathlib import Path
import sys

from pnp_affine_ports import normalize, solve as solve_degrees
from pnp_median_frame import dimacs
from pnp_separator_blocks import solve as solve_blocks, strip


def topology(raw):
    answer, word = solve_degrees(raw)
    if answer is not None:
        return answer, word
    return solve_blocks(raw)


def solve(raw, trace=None):
    answer, word = topology(raw)
    if answer is not None:
        return answer, word
    rows, parity = normalize(raw)
    if rows is None:
        return False, None
    ternary = {abs(t) for row in raw if len(row) == 3 for t in row}
    anchor = {}
    for v in sorted(parity.parent, key=lambda v: (v in ternary, v)):
        root, offset = parity.locate(v)
        anchor.setdefault(root, offset)
    fixed = {}
    while rows:
        live = {abs(t) for row in rows for t in row}
        best, assignment = rows, {}
        for transported in (False, True):
            for bit in (0, 1):
                guess = {v: bit ^ anchor[v] if transported else bit for v in live}
                residual, kept = strip(rows, guess)
                if len(residual) < len(best):
                    best, assignment = residual, kept
        if len(best) == len(rows):
            return None, None
        if trace is not None:
            trace.append((len(rows), len(best), len(assignment)))
        fixed.update(assignment)
        rows = best
        answer, word = topology(rows)
        if answer is False:
            return False, None
        if answer is True:
            fixed.update(word)
            break
    original = {}
    for v in parity.parent:
        root, offset = parity.locate(v)
        original[v] = fixed.get(root, 0) ^ offset
    if not all(any(original[abs(t)] == (t > 0) for t in row) for row in raw):
        raise ArithmeticError("recomputed graph failed to lift a satisfying original assignment")
    return True, original


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    answer, _ = solve(dimacs(parser.parse_args().source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
