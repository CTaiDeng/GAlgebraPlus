"""Recover signed three-choice sites and read their shadow and phase boundary fields."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from pnp_median_frame import two_sat
from pnp_phase_system import clause, project, solve as solve_phases


COLORS = (0, 1, 2)
FULL = frozenset(COLORS)


@dataclass
class Chart:
    sites: list
    lists: list
    neighbors: list
    forbidden: dict


@dataclass
class Result:
    answer: object
    word: object
    method: str


def source_chart(raw):
    rows = set()
    for row in raw:
        if len(row) > 3 or 0 in row:
            raise ValueError("expected nonzero width-three source literals")
        normalized = clause(row)
        if normalized is not None:
            rows.add(normalized)
    if () in rows:
        return False
    owners = {}
    sites = []
    for row in sorted(rows):
        if len(row) != 3 or any(abs(v) in owners for v in row):
            continue
        if all(clause((-a, -b)) in rows for a, b in combinations(row, 2)):
            site = len(sites)
            sites.append(row)
            for j, v in enumerate(row):
                owners[abs(v)] = (site, j, v > 0)
    if any(abs(v) not in owners for row in rows for v in row):
        return None
    grouped = defaultdict(list)
    for row in rows:
        keys = tuple(sorted({owners[abs(v)][0] for v in row}))
        if len(keys) > 2:
            return None
        grouped[keys].append(row)
    lists = [set(COLORS) for site in sites]
    arcs = [[] for site in sites]
    for keys, constraints in grouped.items():
        banned = []
        for word in product(COLORS, repeat=len(keys)):
            picks = dict(zip(keys, word))
            def holds(v):
                site, col, sign = owners[abs(v)]
                return ((picks[site] == col) == sign) == (v > 0)
            if not all(any(holds(v) for v in row) for row in constraints):
                banned.append(word)
        if len(keys) == 1:
            lists[keys[0]].difference_update(w[0] for w in banned)
        elif banned:
            if len(banned) != 3:
                return None
            table, rev = dict(banned), {b: a for a, b in banned}
            if len(table) != 3 or len(rev) != 3:
                return None
            u, v = keys
            arcs[u].append((v, table))
            arcs[v].append((u, rev))
    colors = {}
    for root in range(len(sites)):
        if root in colors:
            continue
        colors[root] = COLORS
        queue = [root]
        for u in queue:
            for v, trans in sorted(arcs[u], key=lambda e: e[0]):
                if v not in colors:
                    chart = [0]*3
                    for x, y in trans.items():
                        chart[y] = colors[u][x]
                    colors[v] = tuple(chart)
                    queue.append(v)
    forbidden = {}
    neighbors = [set() for site in sites]
    for u, edges in enumerate(arcs):
        for v, trans in edges:
            if u < v:
                forbidden[u, v] = frozenset((colors[u][x], colors[v][y]) for x, y in trans.items())
                neighbors[u].add(v)
                neighbors[v].add(u)
    ordered = [tuple(site[colors[i].index(j)] for j in COLORS) for i, site in enumerate(sites)]
    return Chart(ordered, [frozenset(colors[i][x] for x in row) for i, row in enumerate(lists)],
                 neighbors, forbidden)


def parts(vertices, neighbors):
    left = set(vertices)
    groups = []
    while left:
        start = min(left)
        left.remove(start)
        queue = [start]
        for u in queue:
            for v in sorted(neighbors[u] & left):
                left.remove(v)
                queue.append(v)
        groups.append(queue)
    return groups


def bipartition(vertices, graph):
    region = set(vertices)
    groups = parts(region, graph)
    mark = {}
    owner = {}
    for i, group in enumerate(groups):
        mark[group[0]] = 0
        for u in group:
            owner[u] = i
            for v in graph[u] & region:
                if v in mark and mark[v] == mark[u]:
                    return None
                mark[v] = 1 - mark[u]
    return groups, owner, mark


def unit(v, value):
    return v if value else -v


def one_apex(graph, region, allowed, apex, budget, stats):
    near = region & graph[apex]
    far = region - near - {apex}
    shores = bipartition(near, graph)
    if shores is None:
        return False, {}
    shadow = {}
    for u in sorted(far):
        adjacent = graph[u] & far
        if adjacent:
            common = set(near)
            for v in adjacent:
                common.intersection_update(graph[v])
            if not common:
                return None, {}
            shadow[u] = min(common)
    base = bipartition(far, graph)
    if base is None:
        return False, {}
    _, pid, flips = shores
    groups, _, side = base
    count = len(shores[0])
    parent_colors = sorted(allowed[apex])
    if all(allowed[u] == FULL for u in region):
        parent_colors = parent_colors[:1]
    pending = False
    for special in parent_colors:
        ordinary = [t for t in COLORS if t != special]
        common = []
        for u in near:
            axis = pid[u]+1
            for y in (0, 1):
                if ordinary[y ^ flips[u]] not in allowed[u]:
                    common.append((unit(axis, 1-y),))
        if two_sat(common) is None:
            continue
        stored = []
        families = []
        for group in groups:
            raw_arms = []
            projected = []
            boundary = {pid[v]+1 for u in group for v in graph[u] & near}
            boundary.update(pid[shadow[u]]+1 for u in group if u in shadow)
            for phase in (0, 1):
                rows = []
                for u in group:
                    z = count+u+1
                    value = phase ^ side[u]
                    if special not in allowed[u]:
                        rows.append((-z,))
                    if ordinary[value] not in allowed[u]:
                        rows.append((z,))
                    for v in graph[u] & far:
                        if u < v:
                            rows.append((-z, -(count+v+1)))
                    for v in graph[u] & near:
                        rows.append((z, unit(pid[v]+1, 1 ^ value ^ flips[v])))
                    if u in shadow:
                        v = shadow[u]
                        rows.append((-z, unit(pid[v]+1, value ^ flips[v])))
                raw_arms.append(rows)
                projected.append(project(rows, boundary))
            stored.append((group, boundary, raw_arms))
            families.append(tuple(projected))
        result = solve_phases(common, families, budget)
        if stats is not None:
            stats.append((len(region), apex, len(groups), result.bags, result.phases, result.peak, result.answer))
        if result.answer is None:
            pending = True
        elif result.answer:
            values = result.values
            color = {apex: special, **{u: ordinary[values.get(pid[u]+1, 0) ^ flips[u]] for u in near}}
            for group, boundary, arms in stored:
                pins = [(unit(v, values.get(v, 0)),) for v in boundary]
                for phase, rows in enumerate(arms):
                    bits = two_sat(rows+pins)
                    if bits is not None:
                        for u in group:
                            color[u] = special if bits.get(count+u+1, 0) else ordinary[phase ^ side[u]]
                        break
                else:
                    raise ArithmeticError("projected phase has no original local extension")
            if not all(color[u] in allowed[u] and all(color[u] != color[v] for v in graph[u] & region)
                       for u in region):
                raise ArithmeticError("phase reconstruction failed an original colour constraint")
            return True, color
    return (None if pending else False), {}


def ordinary_root(graph, active, allowed, budget, stats):
    total = {}
    pending = False
    for component in parts(active, graph):
        region = set(component)
        for apex in sorted(region, key=lambda u: (-len(graph[u] & region), u)):
            answer, colors = one_apex(graph, region, allowed, apex, budget, stats)
            if answer is False:
                return False, {}
            if answer is True:
                total.update(colors)
                break
        else:
            pending = True
    return (None, {}) if pending else (True, total)


def twisted_root(chart, region, budget, stats):
    diagonal = frozenset((x, x) for x in COLORS)
    edges = {key: banned for key, banned in chart.forbidden.items() if key[0] in region}
    bad = {key for key, banned in edges.items() if banned != diagonal}
    pins = []
    while bad:
        incidence = defaultdict(int)
        for a, b in bad:
            incidence[a] += 1
            incidence[b] += 1
        v = min(incidence, key=lambda u: (-incidence[u], u))
        pins.append(v)
        bad = {edge for edge in bad if v not in edge}
    domains = [sorted(chart.lists[v]) for v in pins]
    work = 1
    for domain in domains:
        work *= len(domain)
    if work > budget:
        return None, {}
    pending = False
    for word in product(*domains):
        fixed = dict(zip(pins, word))
        allowed = {v: set(chart.lists[v]) for v in region}
        for (u, v), forbidden in edges.items():
            if u in fixed and v in fixed:
                if (fixed[u], fixed[v]) in forbidden:
                    break
            elif u in fixed:
                allowed[v].difference_update(y for x, y in forbidden if x == fixed[u])
            elif v in fixed:
                allowed[u].difference_update(x for x, y in forbidden if y == fixed[v])
        else:
            if any(not a for a in allowed.values()):
                continue
            answer, colors = ordinary_root(chart.neighbors, region-set(pins), allowed, budget, stats)
            if answer:
                return True, {**colors, **fixed}
            if answer is None:
                pending = True
    return (None if pending else False), {}


def solve(raw, budget=None, stats=None, *, compile_unrecognized=False):
    raw = [tuple(row) for row in raw]
    if budget is None:
        budget = max(64, 4*(1+len(raw)+sum(map(len, raw))))
    if budget < 1:
        raise ValueError("a positive phase budget is required")
    chart = source_chart(raw)
    if chart is False:
        return Result(False, None, "empty original clause")
    if chart is None:
        if compile_unrecognized:
            return solve_source(raw, budget, stats=stats)
        return Result(None, None, "no signed three-colour chart")
    all_colors = {}
    pending = False
    for group in parts(range(len(chart.sites)), chart.neighbors):
        answer, colors = twisted_root(chart, set(group), budget, stats)
        if answer is False:
            return Result(False, None, "three-colour phase boundary")
        if answer is None:
            pending = True
        else:
            all_colors.update(colors)
    if pending:
        from pnp_matching_boundary import solve_chart
        answer, word, _ = solve_chart(raw, chart, budget)
        if answer is not None:
            return Result(answer, word, "signed matching-edge boundary")
        return Result(None, None, "unresolved three-colour phase boundary")
    bits = {}
    for i, site in enumerate(chart.sites):
        for j, v in enumerate(site):
            bits[abs(v)] = (all_colors[i] == j) == (v > 0)
    names = sorted({abs(v) for row in raw for v in row})
    word = tuple(v if bits.get(v, False) else -v for v in names)
    selected = set(word)
    if not all(selected.intersection(row) for row in raw):
        raise ArithmeticError("colour lift failed an original signed clause")
    return Result(True, word, "three-colour phase boundary")


@dataclass
class MatchingSource:
    names: tuple
    rows: tuple
    reference: int
    triples: tuple
    graph: list
    contradictory: bool

    @staticmethod
    def spin(literal):
        return 2*abs(literal)-1 + int(literal < 0)

    def lift(self, word):
        """Return the colour assignment over this same graph for an original satisfying word."""
        chosen = set(word)
        if self.contradictory or any((v in chosen) == (-v in chosen) for v in self.names):
            raise ValueError("expected an original satisfying assignment")
        value = {i: name in chosen for i, name in enumerate(self.names, 1)}
        value[self.reference] = False
        def truth(lit):
            return value[abs(lit)] == (lit > 0)
        for j, row in enumerate(self.rows):
            a, b, c = map(truth, row)
            if not (a or b or c):
                raise ValueError("word violates an original clause")
            value[self.reference+j+1] = not (a or b)
        colors = {0: 2}
        for i, bit in value.items():
            colors[self.spin(i)] = int(bit)
            colors[self.spin(-i)] = int(not bit)
        first_far = 1+2*len(value)
        for j, (l, m, r) in enumerate(self.triples):
            u = first_far+2*j
            if truth(l) != truth(m):
                colors[u], colors[u+1] = int(not truth(l)), 2
            else:
                colors[u], colors[u+1] = 2, int(not truth(m))
        return colors

    def read(self, colors):
        if self.contradictory or any(colors.get(u) not in COLORS for u in range(len(self.graph))):
            raise ValueError("invalid matching-graph colouring")
        if any(colors[u] == colors[v] for u, row in enumerate(self.graph) for v in row):
            raise ValueError("invalid matching-graph colouring")
        reference = colors[self.spin(self.reference)]
        bits = {i: colors[self.spin(i)] != reference for i in range(1, len(self.names)+1)}
        if not all(any(bits[abs(l)] == (l > 0) for l in row) for row in self.rows):
            raise ArithmeticError("matching-graph word fails an original clause")
        return tuple(name if bits[i] else -name for i, name in enumerate(self.names, 1))


def compile_matching(raw):
    """Total width-three source compiler. Vertex zero is the known common apex."""
    raw = [tuple(row) for row in raw]
    if any(len(row) > 3 or 0 in row for row in raw):
        raise ValueError("expected nonzero width-three source literals")
    names = tuple(sorted({abs(lit) for row in raw for lit in row}))
    index = {v: i for i, v in enumerate(names, 1)}
    contradictory = () in raw
    if contradictory:
        # A fresh pair of opposite units gives the same empty model set.
        n = 1
        rows = [(1, 1, 1), (-1, -1, -1)]
    else:
        n = len(names)
        rows = []
        for raw_row in raw:
            row = tuple(index[abs(l)] if l > 0 else -index[abs(l)] for l in raw_row)
            rows.append(row + (row[-1],)*(3-len(row)))
    reference = n+1
    triples = []
    for j, (l, m, r) in enumerate(rows, 1):
        h = reference+j
        triples.extend(((l, m, h), (-h, r, reference)))
    first_far = 1+2*(reference+len(rows))
    graph = [set() for _ in range(first_far+2*len(triples))]
    def join(u, v):
        graph[u].add(v)
        graph[v].add(u)
    spin = MatchingSource.spin
    for i in range(1, reference+len(rows)+1):
        p, q = spin(i), spin(-i)
        join(0, p)
        join(0, q)
        join(p, q)
    for j, (l, m, r) in enumerate(triples):
        u = first_far+2*j
        for a, b in ((u, u+1), (u, spin(l)), (u, spin(-m)), (u+1, spin(m)), (u+1, spin(-r))):
            join(a, b)
    return MatchingSource(names, tuple(rows), reference, tuple(triples), graph, contradictory)


def solve_source(raw, budget=None, exact=False, stats=None):
    original = [tuple(row) for row in raw]
    source = compile_matching(original)
    if exact:
        budget = 1 << len(source.triples)
    elif budget is None:
        budget = max(64, 4*(1+len(original)+sum(map(len, original))))
    if budget < 1:
        raise ValueError("a positive phase budget is required")
    region = set(range(len(source.graph)))
    allowed = dict.fromkeys(region, FULL)
    answer, colors = one_apex(source.graph, region, allowed, 0, budget, stats)
    if answer is None and not exact:
        from pnp_matching_boundary import solve_compiled
        answer, word, _ = solve_compiled(original, source, budget)
        if answer is not None:
            return Result(answer, word, "signed projection of the original CNF")
        return Result(None, None, "matching-graph field of the original CNF")
    if exact and answer is None:
        raise ArithmeticError("the compiled matching chart failed to cover a source")
    word = source.read(colors) if answer else None
    if word is not None:
        signed = set(word)
        if not all(signed.intersection(row) for row in original):
            raise ArithmeticError("compiled root fails an original row")
    return Result(answer, word, "matching-graph field of the original CNF")


if __name__ == "__main__":
    import argparse
    import sys
    from pathlib import Path
    from pnp_median_frame import dimacs

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--from-sat", action="store_true", help="compile arbitrary width-three clauses to a matching graph")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--budget", type=int)
    group.add_argument("--exact", action="store_true", help="evaluate the complete matching-graph field")
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    raw = dimacs(args.source)
    result = solve_source(raw, args.budget, args.exact) if args.from_sat or args.exact else solve(raw, args.budget)
    print({True: "SAT", False: "UNSAT", None: "DEFER"}[result.answer], result.method)
    if args.witness and result.answer:
        print(" ".join(map(str, result.word)), "0")
