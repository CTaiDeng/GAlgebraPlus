"""Recover a zero-field Boolean matching-edge system and lift its spin root to an original CNF."""

from itertools import combinations, product

from pnp_palette_fibres import FULL, bipartition, compile_matching, parts, source_chart
from pnp_spin_projection import Readout, literal, signed_root


def edge_rows(left, right):
    """Exclude exactly the words that force both ends of a matching edge to use the apex colour."""
    rows = set()
    for a, b in combinations(left, 2):
        for c, d in combinations(right, 2):
            scope = tuple(sorted({abs(t) for t in (a, b, c, d)}))
            for tail in product((0, 1), repeat=len(scope) - 1):
                bits = (0, *tail)
                values = dict(zip(scope, bits))
                if literal(values, a) != literal(values, b) and literal(
                    values, c
                ) != literal(values, d):
                    rows.add(tuple(-v if bit else v for v, bit in zip(scope, bits)))
    return rows


def matching_region(graph, region, apex, limit, exact=False):
    near = region & graph[apex]
    far = region - near - {apex}
    if any(len(graph[v] & far) > 1 for v in far):
        return None
    b = bipartition(near, graph)
    if b is None:
        return False, {}, None
    _, owner, offset = b
    views = {v: (owner[v] + 1) * (-1 if offset[v] else 1) for v in near}
    pairs = [(u, v) for u in sorted(far) for v in graph[u] & far if u < v]
    rows = set()
    for u, v in pairs:
        left = tuple(views[s] for s in sorted(near & graph[u]))
        right = tuple(views[s] for s in sorted(near & graph[v]))
        rows.update(edge_rows(left, right))
    result = signed_root(sorted(rows), limit, exact=exact)
    if result.answer is not True:
        return result.answer, {}, result
    values = {abs(t): result.values.get(abs(t), 0) for t in views.values()}
    colors = {
        apex: 2,
        **{v: literal(values, t) for v, t in views.items()},
        **dict.fromkeys(far, 2),
    }
    for u, v in pairs:
        for x in (u, v):
            free = {0, 1} - {colors[s] for s in near & graph[x]}
            if free:
                colors[x] = min(free)
                break
        else:
            raise ArithmeticError("both endpoints forced to use the apex colour")
    if any(colors[u] == colors[v] for u in region for v in graph[u] & region):
        raise ArithmeticError("lifted spins fail an original graph edge")
    return True, colors, result


def solve_chart(raw, chart, limit):
    if chart is False:
        return False, None, None
    if chart is None or any(s != FULL for s in chart.lists):
        return None, None, None
    if any(any(a != b for a, b in bad) for bad in chart.forbidden.values()):
        return None, None, None
    colors = {}
    pending = False
    traces = []
    for component in parts(range(len(chart.sites)), chart.neighbors):
        vertices = set(component)
        for apex in sorted(vertices, key=lambda v: (-len(chart.neighbors[v]), v)):
            result = matching_region(chart.neighbors, vertices, apex, limit)
            if result is None or result[0] is None:
                continue
            ok, local, stats = result
            if not ok:
                return False, None, stats
            colors.update(local)
            traces.append((min(vertices), stats))
            break
        else:
            pending = True
    if pending:
        return None, None, None
    assignment = {}
    for i, site in enumerate(chart.sites):
        for j, t in enumerate(site):
            assignment[abs(t)] = (colors[i] == j) == (t > 0)
    names = sorted({abs(t) for row in raw for t in row})
    word = tuple(v if assignment.get(v, False) else -v for v in names)
    selected = set(word)
    if not all(selected.intersection(row) for row in raw):
        raise ArithmeticError("original formula rejected its decoded word")
    if len(traces) == 1:
        return True, word, traces[0][1]
    # Components share no variables. Ranks that determine an exponential budget are paid separately.
    result = Readout(
        True,
        {(root, v): value for root, t in traces for v, value in t.values.items()},
        sum(t.eliminated for _, t in traces),
        max((t.max_width for _, t in traces), default=0),
        max((t.live_rows for _, t in traces), default=0),
        (
            sum(t.affine[0] for _, t in traces),
            sum(t.affine[1] for _, t in traces),
            max((t.affine[2] for _, t in traces), default=0),
        ),
        tuple(row for _, t in traces for row in t.tables),
    )
    return True, word, result


def solve_compiled(raw, compiled, limit, exact=False):
    result = signed_root(compiled.triples, limit, exact=exact)
    if result.answer is not True:
        return result.answer, None, result
    reference = result.values.get(compiled.reference, 0)
    word = tuple(
        v if result.values.get(i, 0) ^ reference else -v
        for i, v in enumerate(compiled.names, 1)
    )
    selected = set(word)
    if compiled.contradictory or not all(selected.intersection(row) for row in raw):
        raise ArithmeticError("arbitrary-source projection failed an original clause")
    return True, word, result


def solve_raw(raw, limit=None, *, from_sat=False, exact=False):
    raw = tuple(tuple(row) for row in raw)
    if limit is None:
        limit = max(64, 2 * (1 + len(raw)))
    if limit < 1:
        raise ValueError("positive root budget required")
    if from_sat or exact:
        return solve_compiled(raw, compile_matching(raw), limit, exact)
    return solve_chart(raw, source_chart(raw), limit)


def compile_three_ports(raw):
    """Build the always extensible region; its constant three-port word reads the source root."""
    raw = tuple(tuple(row) for row in raw)
    if any(len(row) > 3 or 0 in row for row in raw):
        raise ValueError("expected nonzero literals and clauses of width at most three")
    names = tuple(sorted({abs(t) for row in raw for t in row}))
    index = {v: i for i, v in enumerate(names, 1)}
    x, y, z, switch = range(len(names) + 1, len(names) + 5)
    parent = [(-switch, x, y, z), (-switch, -x, -y, -z)]
    for row in raw:
        literals = [index[abs(t)] if t > 0 else -index[-t] for t in row]
        parent.append((switch, *literals))
    split = []
    auxiliary = switch
    for row in parent:
        if len(row) <= 3:
            split.append(row)
            continue
        auxiliary += 1
        a, b, c, d = row
        split.extend(((a, b, auxiliary), (-auxiliary, c, d)))
    chart = compile_matching(split)
    sites = {v: i for i, v in enumerate(chart.names, 1)}
    return (
        chart,
        tuple(sites[v] for v in (x, y, z)),
        {v: sites[i] for v, i in index.items()},
    )


def read_three_ports(raw, bits, limit=None, *, exact=False):
    """Return extendibility, and a source model when the lifted assignment satisfies the source."""
    raw = tuple(tuple(row) for row in raw)
    bits = tuple(bits)
    if len(bits) != 3 or any(b not in (0, 1) for b in bits):
        raise ValueError("three Boolean boundary values are required")
    if limit is None:
        limit = max(64, 2 * (1 + len(raw)))
    chart, sites, original = compile_three_ports(raw)
    # Only prescribed ports are coupled. Their common flip is a free permutation of ordinary colours.
    first = sites[0]
    pins = [(first, v if b != bits[0] else -v) for v, b in zip(sites[1:], bits[1:])]
    result = signed_root([*chart.triples, *pins], limit, exact=exact)
    if result.answer is not True:
        return result.answer, None, result
    flip = result.values.get(first, 0) ^ bits[0]
    if any((result.values.get(v, 0) ^ flip) != b for v, b in zip(sites, bits)):
        raise ArithmeticError("projected word fails a prescribed port")
    reference = result.values.get(chart.reference, 0)
    word = tuple(
        v if result.values.get(i, 0) != reference else -v for v, i in original.items()
    )
    selected = set(word)
    if all(selected.intersection(row) for row in raw):
        return True, word, result
    if bits[0] == bits[1] == bits[2]:
        raise ArithmeticError("equal ports failed to return a source model")
    return True, None, result


if __name__ == "__main__":
    import argparse
    import sys
    from pathlib import Path
    from pnp_median_frame import dimacs

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument(
        "--from-sat",
        action="store_true",
        help="compile arbitrary original clauses to signed boundary rows",
    )
    parser.add_argument(
        "--exact",
        action="store_true",
        help="permit unrestricted elimination on the compiled input",
    )
    parser.add_argument("--budget", type=int)
    parser.add_argument(
        "--ports",
        choices=[f"{v:03b}" for v in range(8)],
        help="ask if the prescribed three-port word extends",
    )
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    raw = dimacs(args.source)
    if args.ports is not None:
        answer, word, trace = read_three_ports(
            raw, map(int, args.ports), args.budget, exact=args.exact
        )
        print({True: "EXTENDS", False: "EXCLUDED", None: "DEFER"}[answer])
    else:
        answer, word, trace = solve_raw(
            raw, args.budget, from_sat=args.from_sat, exact=args.exact
        )
        print({True: "SAT", False: "UNSAT", None: "DEFER"}[answer])
    if args.witness and word is not None:
        print("v", *word, 0)
