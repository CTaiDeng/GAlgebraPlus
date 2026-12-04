"""Read the signed NAE score as a cardinality term minus a nonnegative cut cost."""
import argparse
from collections import Counter, deque
from itertools import combinations
from math import comb
from pathlib import Path
import sys

from pnp_median_frame import dimacs
from pnp_nae_energy import Parities, components, packets, substitute


def signed_source(raw):
    """Keep actual complementary packets, or lift an arbitrary CNF using a reference bit."""
    names = {abs(t) for row in raw for t in row}
    direct = packets(raw)
    if direct is not None:
        return direct, Parities(names), None
    reference = max(names, default=0) + 1
    fresh = reference
    edges = []
    for clause in raw:
        literals = list(dict.fromkeys(clause))
        if any(-t in literals for t in literals):
            continue
        if len(literals) < 3:
            edges.append(tuple(literals + [reference]))
        else:
            a, b, c = literals
            fresh += 1
            edges.extend(((a, b, fresh), (-fresh, c, reference)))
    return edges, Parities(names | set(range(reference, fresh + 1))), reference


def cut_completion(size, edges, ones, zeros, budget):
    """Minimum cut extending the two pins, stopped once its cost exceeds budget."""
    if not ones or not zeros:
        return 0
    source, sink = size, size + 1
    owner = [source if ones >> v & 1 else sink if zeros >> v & 1 else v for v in range(size)]
    capacity = [dict() for _ in range(size + 2)]
    direct = 0
    for i, j, weight in edges:
        a, b = owner[i], owner[j]
        if a == b:
            continue
        if {a, b} == {source, sink}:
            direct += weight
        else:
            capacity[a][b] = capacity[a].get(b, 0) + weight
            capacity[b][a] = capacity[b].get(a, 0) + weight
    flow = direct
    while flow <= budget:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b, weight in capacity[a].items():
                if weight and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            break
        delta = budget + 1 - flow
        b = sink
        while b != source:
            a = parent[b]
            delta = min(delta, capacity[a][b])
            b = a
        b = sink
        while b != source:
            a = parent[b]
            capacity[a][b] -= delta
            capacity[b][a] += delta
            b = a
        flow += delta
    return flow


def merge_sizes(left, right, budget, extra=0):
    """Convolve two disjoint sets of vertices, keeping the cheapest witness of each size."""
    merged = {}
    for a, (p, x) in left.items():
        for b, (q, y) in right.items():
            size, cost = a + b, p + q + extra
            if cost <= budget and (size not in merged or cost < merged[size][0]):
                merged[size] = cost, x | y
    return merged


def keep_cheapest(target, values):
    for k, entry in values.items():
        if k not in target or entry[0] < target[k][0]:
            target[k] = entry


def forest_profile(size, edges, budget):
    """Pin a short cover of the non-tree edges and solve the remaining forest for every size."""
    union = Parities(range(size))
    spare = []
    for a, b, _ in edges:
        if union.locate(a)[0] == union.locate(b)[0]:
            spare.append((a, b))
        else:
            union.join(a, b, 0)
    paid = (2 + size + len(edges)).bit_length() - 1
    pins = []
    while spare:
        if len(pins) >= paid:
            return None
        degree = Counter(v for edge in spare for v in edge)
        chosen = min(degree, key=lambda v: (-degree[v], v))
        pins.append(chosen)
        spare = [(a, b) for a, b in spare if chosen != a and chosen != b]
    index = {v: j for j, v in enumerate(pins)}
    neighbours = [[] for _ in range(size)]
    boundary = []
    for a, b, w in edges:
        if a in index or b in index:
            boundary.append((a, b, w))
        else:
            neighbours[a].append((b, w))
            neighbours[b].append((a, w))
    parent, visit = {}, []
    for root in range(size):
        if root in index or root in parent:
            continue
        parent[root] = -1
        stack = [root]
        while stack:
            v = stack.pop()
            visit.append(v)
            for u, _ in neighbours[v]:
                if u != parent[v]:
                    parent[u] = v
                    stack.append(u)
    answer = {}
    for setting in range(1 << len(pins)):
        word = sum(1 << v for j, v in enumerate(pins) if setting >> j & 1)
        fixed_cost = 0
        unary = [[0, 0] for _ in range(size)]
        for a, b, w in boundary:
            if a in index and b in index:
                if (word >> a ^ word >> b) & 1:
                    fixed_cost += w
            else:
                pin, free = (a, b) if a in index else (b, a)
                unary[free][1 ^ (word >> pin & 1)] += w
        if fixed_cost > budget:
            continue
        totals = {word.bit_count(): (fixed_cost, word)}
        records = {}
        for v in reversed(visit):
            states = [{bit: (unary[v][bit], bit << v)} for bit in (0, 1)]
            for u, w in neighbours[v]:
                if parent.get(u) != v:
                    continue
                child = records.pop(u)
                for bit in (0, 1):
                    merged = merge_sizes(states[bit], child[bit], budget)
                    keep_cheapest(merged, merge_sizes(states[bit], child[1-bit], budget, w))
                    states[bit] = merged
            if parent[v] == -1:
                possible = states[0]
                keep_cheapest(possible, states[1])
                totals = merge_sizes(totals, possible, budget)
            else:
                records[v] = states
        keep_cheapest(answer, totals)
    return answer


def local_table(vertices, edges, budget):
    """For each side size retain a least-cost word. Complementary cuts are counted once."""
    size = len(vertices)
    full = (1 << size) - 1
    table = {0: (0, 0), size: (0, full)}
    if budget == 0 or size == 1:
        return table
    index = {v: j for j, v in enumerate(vertices)}
    local = [(index[a], index[b], w) for a, b, w in edges]
    # A spanning tree already limits cuts of weight at most two to O(size^2) words.
    if budget > 2:
        forest = forest_profile(size, local, budget)
        if forest is not None:
            return forest
    degree = Counter()
    for a, b, w in local:
        degree[a] += w
        degree[b] += w
    limit = max(64, 4 * size * size)
    k = min((size - 1) // 2, budget // max(degree.values()))
    if comb(size - 1, k) > limit:
        return None
    count = 0
    stack = [(1, 0, 1, 0)]
    while stack:
        i, ones, zeros, price = stack.pop()
        if i == size:
            count += 1
            if count > limit:
                return None
            for word in (ones, full ^ ones):
                side = word.bit_count()
                if side not in table or price < table[side][0]:
                    table[side] = price, word
            continue
        bit = 1 << i
        for yellow, blue in ((ones, zeros | bit), (ones | bit, zeros)):
            amount = cut_completion(size, local, yellow, blue, budget)
            if amount <= budget:
                stack.append((i + 1, yellow, blue, amount))
    return table


def cost_components(n, deficits):
    links = Parities(range(n))
    for a, b, _ in deficits:
        links.join(a, b, 0)
    vertices, edges = {}, {}
    for i in range(n):
        root = links.locate(i)[0]
        vertices.setdefault(root, []).append(i)
    for a, b, price in deficits:
        root = links.locate(a)[0]
        edges.setdefault(root, []).append((a, b, price))
    return [(vs, edges.get(root, [])) for root, vs in vertices.items()]


def gauge_attempt(n, rows_count, weights, switch, trace):
    signed = {(a,b): (-w if (switch >> a ^ switch >> b) & 1 else w)
              for (a,b), w in weights.items()}
    baseline = max(0, max(signed.values(), default=0))
    opposite = (3 * rows_count - sum(signed.values())) // 2
    budget = baseline * (n * n // 4) + opposite - 2 * rows_count
    if trace is not None:
        trace.append(("gauge", baseline, opposite, budget))
    if budget < 0:
        return False, None
    if baseline == 0:
        return (True, switch) if opposite == 2 * rows_count else (False, None)
    deficits = []
    for a, b in combinations(range(n), 2):
        price = baseline - signed.get((a, b), 0)
        if price:
            deficits.append((a, b, price))
    totals = {0: (0, 0)}
    for vertices, edges in cost_components(n, deficits):
        table = local_table(vertices, edges, budget)
        if table is None:
            return None, None
        if trace is not None:
            trace.append(("component", len(vertices), len(table)))
        options = {}
        for k, (cost, word) in table.items():
            expanded = sum(1 << v for j, v in enumerate(vertices) if word >> j & 1)
            options[k] = cost, expanded
        totals = merge_sizes(totals, options, budget)
    for size, (price, word) in totals.items():
        if opposite + baseline * size * (n - size) - price == 2 * rows_count:
            return True, word ^ switch
    return False, None


def solve_component(edges, trace=None):
    names = sorted({abs(t) for row in edges for t in row})
    n = len(names)
    index = {v: j for j, v in enumerate(names)}
    weights = Counter()
    for row in edges:
        for a, b in combinations(row, 2):
            key = tuple(sorted((index[abs(a)], index[abs(b)])))
            weights[key] += 1 if (a < 0) == (b < 0) else -1
    # Signing a star positively recovers any hidden switch whose centre saw only positive pairs.
    switches = [0] * n
    for (a, b), w in weights.items():
        if w < 0:
            switches[a] |= 1 << b
            switches[b] |= 1 << a
    # Try the tightest certified cut budget first. A switch changes only coordinates.
    def budget_key(switch):
        values = [(-w if (switch >> a ^ switch >> b) & 1 else w)
                  for (a, b), w in weights.items()]
        return max(0, max(values, default=0)) * (n*n//4) + (3*len(edges)-sum(values))//2

    for switch in sorted(dict.fromkeys([0, *switches]), key=budget_key):
        answer, word = gauge_attempt(n, len(edges), weights, switch, trace)
        if answer is not None:
            return answer, ({v: word >> j & 1 for j, v in enumerate(names)} if answer else None)
    return None, None


def solve(raw, trace=None):
    edges, parity, reference = signed_source(raw)
    while True:
        edges, changed = substitute(edges, parity)
        if edges is None:
            return False, None
        if not changed:
            break
    model = {}
    deferred = False
    for group in components(edges):
        answer, word = solve_component(group, trace)
        if answer is False:
            return False, None
        if answer is None:
            deferred = True
        else:
            model.update(word)
    if deferred:
        return None, None
    def raw_value(v):
        root, offset = parity.locate(v)
        return model.get(root, 0) ^ offset
    flip = raw_value(reference) if reference is not None else 0
    original = {abs(t): raw_value(abs(t)) ^ flip for row in raw for t in row}
    if not all(any(original[abs(t)] == (t > 0) for t in row) for row in raw):
        raise ArithmeticError("cut profile did not lift to the original formula")
    return True, original


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    result, _ = solve(dimacs(parser.parse_args().source))
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[result])


if __name__ == "__main__":
    main()
