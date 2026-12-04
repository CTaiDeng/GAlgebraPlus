"""Exact Boolean phase unions and their unary or two-coordinate boundary equations."""

from dataclasses import dataclass
from itertools import combinations, product

from pnp_median_frame import two_sat


def clause(values):
    terms = set(values)
    if any(-literal in terms for literal in terms):
        return None
    return tuple(sorted(terms, key=abs))


def compact(rows):
    result = {row for values in rows if (row := clause(values)) is not None}
    units = {row[0] for row in result if len(row) == 1}
    if () in result or any(-unit in units for unit in units):
        return ((),)
    return tuple(sorted(row for row in result if len(row) < 2 or not units.intersection(row)))


def project(rows, visible):
    """Eliminate private bits by resolving the two possible signs. Width stays at most two."""
    rows = set(compact(rows))
    if any(len(row) > 2 for row in rows):
        raise ValueError("phase projection requires binary clauses")
    hidden = {abs(literal) for row in rows for literal in row} - set(visible)
    for v in sorted(hidden):
        positive = [row for row in rows if v in row]
        negative = [row for row in rows if -v in row]
        rows.difference_update(positive)
        rows.difference_update(negative)
        for p in positive:
            for q in negative:
                resolvent = clause(t for t in p + q if abs(t) != v)
                if resolvent == ():
                    return ((),)
                if resolvent is not None:
                    rows.add(resolvent)
    return compact(rows)


class Implications:
    """Test whether a set of pins extends to a model of one satisfiable binary system."""

    def __init__(self, rows):
        self.valid = two_sat(rows) is not None
        self.graph = {}
        self.closure = {}
        if self.valid:
            for row in rows:
                a, b = row[0], row[-1]
                self.graph.setdefault(-a, set()).add(b)
                self.graph.setdefault(-b, set()).add(a)

    def reaches(self, literal):
        if literal not in self.closure:
            reached = {literal}
            stack = [literal]
            while stack:
                for target in self.graph.get(stack.pop(), ()):
                    if target not in reached:
                        reached.add(target)
                        stack.append(target)
            self.closure[literal] = reached
        return self.closure[literal]

    def possible(self, pins):
        return self.valid and all(-q not in self.reaches(p) for p in pins for q in pins)


def scope(rows):
    return frozenset(abs(literal) for row in rows for literal in row)


def blocking(names, bits):
    return tuple(-v if bit else v for v, bit in zip(names, bits))


def phase_union(left, right):
    """Return common binary clauses and any two alternatives still needed after projection."""
    left, right = compact(left), compact(right)
    a, b = Implications(left), Implications(right)
    if not a.valid:
        return right if b.valid else ((),), None
    if not b.valid:
        return left, None
    if left == right:
        return left, None
    names = sorted(scope(left) | scope(right))
    hull = []
    for width in (1, 2):
        for pair in combinations(names, width):
            for flags in product((0, 1), repeat=width):
                pin = blocking(pair, flags)
                if not a.possible(pin) and not b.possible(pin):
                    hull.append(tuple(-s for s in pin))
    hull = compact(hull)
    common = Implications(hull)
    for c in left:
        for d in right:
            if common.possible(tuple(-v for v in c + d)):
                return hull, (left, right)
    return hull, None


def components(vertices, graph, removed):
    unseen = set(vertices) - set(removed)
    groups = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        part = {start}
        queue = [start]
        while queue:
            for nxt in graph[queue.pop()]:
                if nxt in unseen:
                    unseen.remove(nxt)
                    part.add(nxt)
                    queue.append(nxt)
        groups.append(part)
    return groups


def split_bag(vertices, graph):
    if len(vertices) <= 2:
        return None
    if all(len(graph[v] & vertices) == len(vertices)-1 for v in vertices):
        return None
    ordered = sorted(vertices, key=lambda v: (-len(graph[v] & vertices), v))
    for width in (0, 1, 2):
        for cut in combinations(ordered, width):
            groups = components(vertices, graph, cut)
            if len(groups) >= 2:
                side = min(groups, key=lambda g: (abs(2*len(g)-len(vertices)+width), min(g)))
                return side | set(cut), vertices-side, cut
    return None


def decomposition(names, supports):
    """Split cliques between two bags while preserving the connected occurrence of every bit."""
    graph = {v: set() for v in names}
    for support in supports:
        for u, v in combinations(support, 2):
            graph[u].add(v)
            graph[v].add(u)
    bags = [set(names)]
    tree = [set()]
    pending = [0]
    while pending:
        index = pending.pop()
        old = bags[index]
        split = split_bag(old, graph)
        if split is None:
            continue
        left, right, cut = split
        if len(cut) == 2:
            u, v = cut
            graph[u].add(v)
            graph[v].add(u)
        new = len(bags)
        bags[index] = left
        bags.append(right)
        tree.append(set())
        for neighbor in list(tree[index]):
            interface = old & bags[neighbor]
            if interface <= left:
                continue
            if not interface <= right:
                raise ArithmeticError("a previously shared coordinate set was split")
            tree[index].remove(neighbor)
            tree[neighbor].remove(index)
            tree[neighbor].add(new)
            tree[new].add(neighbor)
        tree[index].add(new)
        tree[new].add(index)
        pending.extend((index, new))
    return bags, tree


@dataclass
class PhaseResult:
    answer: object
    values: dict
    bags: int
    phases: int
    peak: int


def solve(base, families, budget):
    """Read the existential root. Keep a preimage for every accepted separator assignment."""
    common = list(base)
    exceptional = []
    for left, right in families:
        hull, arms = phase_union(left, right)
        common.extend(hull)
        if arms is not None:
            exceptional.append(arms)
    while True:
        common = compact(common)
        bounds = Implications(common)
        if not bounds.valid:
            return PhaseResult(False, {}, 0, len(exceptional), 0)
        kept = []
        additions = []
        for left, right in exceptional:
            if two_sat(common + left) is None:
                additions.extend(right)
            elif two_sat(common + right) is None:
                additions.extend(left)
            elif any(bounds.possible(tuple(-v for v in c+d)) for c in left for d in right):
                kept.append((left, right))
        changed = len(kept) < len(exceptional)
        exceptional = kept
        if not additions or not changed:
            break
        common = common + tuple(additions)

    factors = [((row,),) for row in common]
    factors.extend(exceptional)
    supports = [frozenset().union(*(scope(arm) for arm in factor)) for factor in factors]
    names = set().union(*supports)
    bags, tree = decomposition(names, supports)
    local = [[] for bag in bags]
    for factor, support in zip(factors, supports):
        host = min((i for i, bag in enumerate(bags) if support <= bag), key=lambda i: len(bags[i]))
        local[host].append(factor)
    parent = {0: None}
    order = [0]
    for i in order:
        for j in sorted(tree[i] - {parent[i]}):
            parent[j] = i
            order.append(j)
    interfaces = {i: tuple(sorted(bags[i] & bags[parent[i]])) if parent[i] is not None else () for i in order}
    tables = {}
    peak = max((sum(len(factor) == 2 for factor in parts) for parts in local), default=0)
    for i in reversed(order):
        fixed = []
        choices = []
        for factor in local[i]:
            if len(factor) == 1:
                fixed.extend(factor[0])
            else:
                choices.append(factor)
        for child in sorted(tree[i] - {parent[i]}):
            boundary = interfaces[child]
            fixed.extend(blocking(boundary, word) for word in product((0, 1), repeat=len(boundary))
                         if word not in tables[child])
        if (1 << len(choices)) > budget:
            return PhaseResult(None, {}, len(bags), len(exceptional), peak)
        boundary = interfaces[i]
        accepted = {}
        for word in product((0, 1), repeat=len(boundary)):
            pins = [(v if bit else -v,) for v, bit in zip(boundary, word)]
            for selected in product(*choices):
                constraints = [*fixed, *pins, *(row for arm in selected for row in arm)]
                solution = two_sat(constraints)
                if solution is not None:
                    accepted[word] = {v: solution.get(v, 0) for v in bags[i]}
                    break
        if not accepted:
            return PhaseResult(False, {}, len(bags), len(exceptional), peak)
        tables[i] = accepted
    values = {}
    for i in order:
        key = tuple(values[v] for v in interfaces[i])
        values.update(tables[i][key])
    return PhaseResult(True, values, len(bags), len(exceptional), peak)
