"""Project clause bags found by vertex cuts, then solve their common boundary equations."""
import argparse
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path
import sys

from pnp_affine_ports import normalize, project, solve_tables, tabulate
from pnp_median_frame import dimacs


class VertexCuts:
    """A split-vertex network on dense indices. Only the augmented arcs need a reset."""

    def __init__(self, graph, order):
        self.graph = graph
        self.order = order
        self.arcs = [[] for _ in range(2 * len(graph))]
        self.target = []
        self.capacity = []
        self.positive = set()
        for v, neighbours in enumerate(graph):
            self.add(2 * v, 2 * v + 1, 1)
            for u in sorted(neighbours):
                self.add(2 * v + 1, 2 * u, order)

    def add(self, source, target, capacity):
        edge = len(self.target)
        self.arcs[source].append(edge)
        self.arcs[target].append(edge + 1)
        self.target.extend((target, source))
        self.capacity.extend((capacity, 0))

    def separation(self, x, y):
        """Return a side and the separator, or None for an inseparable pair."""
        key = (min(x, y), max(x, y))
        if y in self.graph[x] or key in self.positive:
            return None
        if len(self.graph[x] & self.graph[y]) >= self.order:
            self.positive.add(key)
            return None
        source, sink = 2 * x + 1, 2 * y
        used = []
        try:
            for _ in range(self.order):
                parent = [-1] * len(self.arcs)
                parent[source] = -2
                todo = deque([source])
                while todo and parent[sink] == -1:
                    v = todo.popleft()
                    for edge in self.arcs[v]:
                        u = self.target[edge]
                        if self.capacity[edge] and parent[u] == -1:
                            parent[u] = edge
                            todo.append(u)
                if parent[sink] == -1:
                    cut = {v for v in range(len(self.graph)) if v != x and
                           parent[2 * v] != -1 and parent[2 * v + 1] == -1}
                    side = {v for v in range(len(self.graph)) if parent[2 * v + 1] != -1} - cut
                    return side, cut
                v = sink
                while v != source:
                    edge = parent[v]
                    self.capacity[edge] -= 1
                    self.capacity[edge ^ 1] += 1
                    used.append(edge)
                    v = self.target[edge ^ 1]
            self.positive.add(key)
            return None
        finally:
            for edge in reversed(used):
                self.capacity[edge] += 1
                self.capacity[edge ^ 1] -= 1


def blocks(graph, order=5):
    """Maximal sets of at least order vertices inseparable in the original graph."""
    network = VertexCuts(graph, order)
    pending = [set(range(len(graph)))]
    result = []
    while pending:
        candidate = pending.pop()
        if len(candidate) < order:
            continue
        names = sorted(candidate)
        partition = None
        for i, x in enumerate(names[:order]):
            for y in names[i + 1:]:
                partition = network.separation(x, y)
                if partition is not None:
                    break
            if partition is not None:
                break
        if partition is None:
            result.append(candidate)
        else:
            side, cut = partition
            pending.extend((candidate & (side | cut), candidate - side))
    return result


def clause_bags(rows):
    names = sorted({abs(t) for row in rows for t in row})
    dense = {v: j for j, v in enumerate(names)}
    graph = [set() for _ in names]
    for row in rows:
        for a, b in combinations(map(abs, row), 2):
            i, j = dense[a], dense[b]
            graph[i].add(j)
            graph[j].add(i)
    pieces = sorted((tuple(names[v] for v in sorted(part)) for part in blocks(graph)),
                    key=lambda part: (len(part), part))
    owners = defaultdict(set)
    for j, part in enumerate(pieces):
        for v in part:
            owners[v].add(j)
    groups = defaultdict(list)
    loose = []
    for row in rows:
        choices = set.intersection(*(owners[abs(t)] for t in row))
        if choices:
            groups[min(choices)].append(row)
        else:
            loose.append([row])
    return list(groups.values()) + loose


def strip(rows, guess):
    """Fix a partial assignment only if it satisfies every clause it touches."""
    fixed = dict(guess)
    while True:
        remove = set()
        for row in rows:
            selected = [t for t in row if abs(t) in fixed]
            if selected and not any(fixed[abs(t)] == (t > 0) for t in selected):
                remove.update(map(abs, selected))
        if not remove:
            break
        for v in remove:
            del fixed[v]
    return [row for row in rows if all(abs(t) not in fixed for t in row)], fixed


def solve(raw, trace=None):
    rows, parity = normalize(raw)
    if rows is None:
        return False, None
    cap = max(8, (2 + sum(map(len, raw))).bit_length() - 1)
    groups = clause_bags(rows)
    supports = [{abs(t) for row in group for t in row} for group in groups]
    membership = Counter(v for support in supports for v in support)
    interface = {v for v, count in membership.items() if count > 1}
    axes = {v: 1 << j for j, v in enumerate(sorted(interface))}
    if trace is not None:
        trace.append(("bags", tuple(sorted(map(len, supports))), len(interface), cap))
    # A copied original name occurring only in binary rows is also a useful zero guess.
    ternary = {abs(t) for row in raw if len(row) == 3 for t in row}
    source_zero = {}
    for v in sorted(parity.parent, key=lambda v: (v in ternary, v)):
        root, offset = parity.locate(v)
        source_zero.setdefault(root, offset)
    tables, extensions, model = {}, [], {}
    for group, support in zip(groups, supports):
        remaining, local, fixed = support, group, {}
        if len(support) > cap:
            private = support - interface
            proposals = ({v: val for v in private} for val in (0, 1))
            transported = ({v: source_zero[v] ^ val for v in private} for val in (0, 1))
            for guess in (*proposals, *transported):
                other, assignment = strip(group, guess)
                live = {abs(t) for row in other for t in row}
                if len(live) < len(remaining):
                    remaining, local, fixed = live, other, assignment
                if len(remaining) <= cap:
                    break
            if len(remaining) > cap:
                return None, None
        model.update(fixed)
        boundary = tuple(sorted(remaining & interface))
        part = tabulate(local, boundary, tuple(sorted(remaining - interface)))
        key = tuple(axes[v] for v in boundary)
        if key in tables:
            tables[key].intersection_update(part.extensions)
        else:
            tables[key] = set(part.extensions)
        extensions.append((key, part))
    answer, bits = solve_tables(tables, len(axes), cap, trace)
    if answer is not True:
        return answer, None
    model.update((v, int(bool(bits & axis))) for v, axis in axes.items())
    for key, part in extensions:
        word = part.extensions[project(bits, key)]
        model.update((v, word >> i & 1) for i, v in enumerate(part.private))
    result = {}
    for v in parity.parent:
        root, offset = parity.locate(v)
        result[v] = model.get(root, 0) ^ offset
    if not all(any(result[abs(t)] == (t > 0) for t in row) for row in raw):
        raise ArithmeticError("separator extension failed an original clause")
    return True, result


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    answer, _ = solve(dimacs(parser.parse_args().source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[answer])


if __name__ == "__main__":
    main()
