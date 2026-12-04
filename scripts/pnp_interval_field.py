"""Boolean and scalar Dirichlet readback for a state constrained by one or more parent intervals."""

from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod


@dataclass
class Network:
    parents: dict
    low: int
    high: int

    @classmethod
    def make(cls, rows, low, high, names=()):
        if low == high:
            raise ValueError("the two Dirichlet states must be distinct")
        parents = {v: set() for v in (*names, low, high)}
        for head, tail in rows:
            tail = tuple(sorted(set(tail)))
            if not 1 <= len(tail) <= 2:
                raise ValueError("an interval needs one or two parents")
            parents.setdefault(head, set())
            for v in tail:
                parents.setdefault(v, set())
            if head not in tail:
                parents[head].add(tail)
        return cls(
            {v: tuple(sorted(rows)) for v, rows in sorted(parents.items())}, low, high
        )

    def rows(self):
        return [(v, row) for v, tails in self.parents.items() for row in tails]

    def accepts(self, bits):
        return (
            set(bits) == set(self.parents)
            and bits[self.low] == 0
            and bits[self.high] == 1
            and all(b in (0, 1) for b in bits.values())
            and all(bits[v] in [bits[p] for p in row] for v, row in self.rows())
        )


@dataclass
class Result:
    answer: object
    values: dict
    method: str
    checked: int = 0
    certificate: tuple = ()


def residual(net, field):
    if (
        set(field) != set(net.parents)
        or field[net.low] != 0
        or field[net.high] != 1
        or any(v < 0 or v > 1 for v in field.values())
    ):
        raise ValueError(
            "field must take the two prescribed endpoint values and lie in [0,1]"
        )
    return max(
        (
            max(
                0,
                field[v] - max(field[p] for p in row),
                min(field[p] for p in row) - field[v],
            )
            for v, row in net.rows()
        ),
        default=0,
    )


def round_gap(net, field):
    """Use the largest gap in the actual level set. Keep the original boundary and verify every row."""
    radius = residual(net, field)
    levels = sorted(set(field.values()))
    low, high = max(zip(levels, levels[1:]), key=lambda pair: pair[1] - pair[0])
    if radius >= high - low:
        return None
    bits = {v: int(h >= high) for v, h in field.items()}
    if not net.accepts(bits):
        raise ArithmeticError("interval rounding failed a boundary or an original row")
    return bits


def policy_field(net, policy):
    """Each pair chooses a lower witness and an upper witness on the same row."""
    rows = net.rows()
    if len(policy) != len(rows):
        raise ValueError("one pair of witnesses per interval is required")
    edges = {v: set() for v in net.parents}
    for (v, row), (lower, upper) in zip(rows, policy):
        if lower not in row or upper not in row:
            raise ValueError("witness outside its parent set")
        edges[v].add(lower)
        edges[upper].add(v)
    dist = {net.low: 0}
    queue = deque([net.low])
    while queue:
        u = queue.popleft()
        for v in edges[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    length = dist.get(net.high)
    if length is None:
        return Fraction(0), {v: int(v not in dist) for v in net.parents}
    field = {v: Fraction(min(dist.get(v, length), length), length) for v in net.parents}
    return Fraction(1, length), field


def exact_radius(net, limit=None):
    """Minimize the common scalar residual, with an explicit optional bound on the selector search."""
    choices = [tuple(product(row, repeat=2)) for _, row in net.rows()]
    if limit is not None and prod(map(len, choices)) > limit:
        return None
    best = None
    for choices_here in product(*choices):
        value, field = policy_field(net, choices_here)
        if best is None or value < best[0]:
            best = (value, field, choices_here)
        if value == 0:
            break
    if residual(net, best[1]) != best[0]:
        raise ArithmeticError("optimal selector and scalar field disagree")
    return best


def topological_order(net):
    waiting = {}
    below = defaultdict(list)
    for v, tails in net.parents.items():
        parents = {p for row in tails for p in row}
        waiting[v] = len(parents)
        for p in parents:
            below[p].append(v)
    queue = deque(v for v in net.parents if not waiting[v])
    order = []
    while queue:
        v = queue.popleft()
        order.append(v)
        for w in below[v]:
            waiting[w] -= 1
            if not waiting[w]:
                queue.append(w)
    return order if len(order) == len(net.parents) else None


def disjoint_paths(net, order):
    """Two vertex-capacity augmentations in the head-to-parent DAG, including residual reverse arcs."""
    names = tuple(net.parents)
    at = {v: i for i, v in enumerate(names)}
    count = len(names)
    source, target = 2 * count, 2 * count + 1
    capacities = [{} for _ in range(2 * count + 2)]

    def add(a, b):
        capacities[a][b] = 1
        capacities[b].setdefault(a, 0)

    for v, i in at.items():
        add(2 * i, 2 * i + 1)
        tails = net.parents[v]
        if tails:
            for p in tails[0]:
                add(2 * i + 1, 2 * at[p])
        else:
            add(2 * i + 1, target)
    for v in (net.low, net.high):
        add(source, 2 * at[v])
    flow = [a.copy() for a in capacities]
    for unit in range(2):
        queue = deque([source])
        parent = {source: None}
        while queue and target not in parent:
            a = queue.popleft()
            for b, avail in flow[a].items():
                if avail and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if target not in parent:
            cut = sum(
                cap
                for a in parent
                for b, cap in capacities[a].items()
                if b not in parent
            )
            if cut != unit:
                raise ArithmeticError("residual cut disagrees with the computed flow")
            return Result(False, {}, "two paths", unit, (cut, tuple(sorted(parent))))
        b = target
        while b != source:
            a = parent[b]
            flow[a][b] -= 1
            flow[b][a] += 1
            b = a
    values = {}
    paths = []
    for v, bit in ((net.low, 0), (net.high, 1)):
        path = []
        while True:
            if v in values:
                raise ArithmeticError("the two retained paths meet")
            path.append(v)
            values[v] = bit
            tails = net.parents[v]
            if not tails:
                break
            source_id = 2 * at[v] + 1
            v = next(p for p in tails[0] if flow[source_id][2 * at[p]] == 0)
        paths.append(tuple(path))
    for v in order:
        if v not in values:
            tails = net.parents[v]
            values[v] = values[tails[0][0]] if tails else 0
    if not net.accepts(values):
        raise ArithmeticError("path extension failed a parent interval")
    return Result(True, values, "two paths", 2, tuple(paths))


def path_read(net, order, heads, positive, limit):
    """Colour every multiple-rule head alike. On the other side a single root-to-leaf path suffices."""
    root = net.low if positive else net.high
    required = set(heads) | {net.high if positive else net.low}
    if root in required:
        return Result(False, {}, "avoiding a path")
    counts = {}
    for v in order:
        rows = net.parents[v]
        if v in required:
            counts[v] = 0
        elif not rows:
            counts[v] = 1
        else:
            counts[v] = min(limit + 1, sum(counts[p] for p in rows[0]))
    if counts[root] > limit:
        return Result(None, {}, "path budget", counts[root])
    todo = [(root, None)] if counts[root] else []
    checked = 0
    while todo:
        v, previous = todo.pop()
        trail = (v, previous)
        if net.parents[v]:
            for p in net.parents[v][0]:
                if counts[p]:
                    todo.append((p, trail))
            continue
        checked += 1
        excluded = set()
        while trail is not None:
            point, trail = trail
            excluded.add(point)
        possible = set()
        for point in order:
            if point not in excluded and all(
                any(p in possible for p in row) for row in net.parents[point]
            ):
                possible.add(point)
        if required <= possible:
            bits = {i: positive if i in possible else 1 - positive for i in order}
            if not net.accepts(bits):
                raise ArithmeticError(
                    "viable-set complement failed its source interval"
                )
            return Result(
                True, bits, "avoiding a path", checked, tuple(sorted(excluded))
            )
    return Result(False, {}, "avoiding a path", checked)


def minimal_requirements(candidates, limit):
    """Keep inclusion-minimal partial colour assignments, with one lifting history each."""
    kept = {}
    for zero, one, history in candidates:
        if (zero, one) in kept:
            continue
        if any(a & zero == a and b & one == b for a, b in kept):
            continue
        dominated = [(a, b) for a, b in kept if zero & a == zero and one & b == one]
        for key in dominated:
            del kept[key]
        kept[zero, one] = history
        if limit is not None and len(kept) > limit:
            return None
    return kept


def frontier_read(net, order, limit):
    """Eliminate heads in reverse topological order; merge alternative obligations on the same suffix."""
    masks = {v: 1 << i for i, v in enumerate(order)}
    states = {(masks[net.low], masks[net.high]): None}
    peak = 1
    for v in reversed(order):
        tag = masks[v]
        rows = net.parents[v]
        skipped = []
        branches = [[], []]
        for (zero, one), history in states.items():
            if (zero | one) & tag:
                bits = (int(bool(one & tag)),)
            elif len(rows) > 1:
                bits = (0, 1)
            else:
                skipped.append((zero, one, history))
                continue
            for b in bits:
                branches[b].append((zero & ~tag, one & ~tag, (v, b, history)))
        merged = list(skipped)
        for b, starts in enumerate(branches):
            if not starts:
                continue
            current = minimal_requirements(starts, limit)
            if current is None:
                return Result(None, {}, "frontier budget", limit + 1)
            for row in rows:
                parent_masks = tuple(masks[p] for p in row)

                def alternatives():
                    for (zero, one), prev in current.items():
                        same, opp = (one, zero) if b else (zero, one)
                        if any(same & p for p in parent_masks):
                            yield zero, one, prev
                        else:
                            for p in parent_masks:
                                if not opp & p:
                                    yield (
                                        (zero, one | p, prev)
                                        if b
                                        else (zero | p, one, prev)
                                    )

                current = minimal_requirements(alternatives(), limit)
                if current is None:
                    return Result(None, {}, "frontier budget", limit + 1)
                peak = max(peak, len(current))
            merged.extend((lo, hi, hist) for (lo, hi), hist in current.items())
        states = minimal_requirements(merged, limit)
        if states is None:
            return Result(None, {}, "frontier budget", limit + 1)
        peak = max(peak, len(states))
        if not states:
            return Result(False, {}, "merged boundary assignments", peak)
    chosen = states[(0, 0)]
    values = {}
    while chosen is not None:
        v, b, chosen = chosen
        values[v] = b
    for v in order:
        if v not in values:
            rows = net.parents[v]
            values[v] = values[rows[0][0]] if rows else 0
    if not net.accepts(values):
        raise ArithmeticError("merged boundary assignments failed the original rules")
    return Result(True, values, "merged boundary assignments", peak)


def solve_network(net, limit=1024, *, exact=False, metric=True):
    if limit < 1:
        raise ValueError("positive path budget required")
    order = topological_order(net)
    if order is not None:
        heads = [v for v in order if len(net.parents[v]) > 1]
        if not heads:
            return disjoint_paths(net, order)
        paid = 0
        deferred = False
        for bit in (0, 1):
            r = path_read(net, order, heads, bit, limit)
            if r.answer is True:
                return r
            deferred |= r.answer is None
            paid += r.checked
        if len(heads) == 1 and not deferred:
            return Result(False, {}, "avoiding a path", paid)
        merged = frontier_read(net, order, None if exact else limit)
        if merged.answer is not None:
            return merged
    if metric:
        from pnp_metric_field import reduce_source
        geometry=reduce_source(net,limit)
        if geometry.answer is not None:
            return geometry
    best = exact_radius(net, None if exact else limit)
    if best is None:
        return Result(None, {}, "selector budget")
    radius, field, _ = best
    bits = round_gap(net, field) if not radius else {}
    return Result(radius == 0, bits, "scalar residual", certificate=(radius,))


def compact_source(raw):
    raw = tuple(map(tuple, raw))
    if any(len(row) > 3 or 0 in row for row in raw):
        raise ValueError("expected nonzero literals and original width at most three")
    return raw, tuple(sorted({abs(t) for row in raw for t in row}))


def compile_source(raw, *, shallow=False):
    """Compile without a satisfying assignment. Return the actual positive literal for every source name."""
    raw, names = compact_source(raw)
    n = len(names)
    terms = {v: i + 1 for i, v in enumerate(names)}
    low, high = 2 * n + 1, 2 * n + 2
    aux = high
    rules = []

    def fresh():
        nonlocal aux
        aux += 1
        return aux

    def lit(t):
        return terms[abs(t)] + (n if t < 0 else 0)

    def require(v, tail):
        rules.append((v, tuple(tail)))

    if shallow:
        # First build the Boolean between constraints with reusable opposite source literals.
        for v in terms.values():
            require(low, (v, v + n))
            require(high, (v, v + n))
        for row in raw:
            terms_here = tuple(map(lit, row))
            if len(row) == 3:
                h = fresh()
                require(h, terms_here[:2])
                require(high, (h, terms_here[2]))
            else:
                require(high, terms_here or (low,))
        demands = rules
        rules = []
        for v, tail in demands:
            h = fresh()
            require(h, tail)
            require(h, (v,))
    else:
        # One exceptional head checks every clause and every positive/negative literal pair.
        reference = fresh()
        require(high, (reference,))
        previous = low
        for v in terms.values():
            following = fresh()
            require(previous, (v, v + n))
            require(v, (following, reference))
            require(v + n, (following, reference))
            require(high, (v, v + n))
            previous = following
        for row in raw:
            terms_here = tuple(map(lit, row))
            if len(row) == 3:
                h = fresh()
                require(h, terms_here[:2])
                require(high, (h, terms_here[2]))
            else:
                require(high, terms_here or (low,))
    net = Network.make(rules, low, high, range(1, aux + 1))
    return net, terms


def read_original(raw, values, terms):
    word = tuple(v if values[i] else -v for v, i in terms.items())
    chosen = set(word)
    if not all(chosen.intersection(row) for row in raw):
        raise ArithmeticError("Dirichlet word failed an original clause")
    return word


def network_cnf(net):
    """All constraints are actual width-three clauses. Fix the endpoints only up to the common flip."""
    raw = [(net.low, net.high), (-net.low, -net.high)]
    for v, row in net.rows():
        clause = (-v, *row)
        raw.extend((clause, tuple(-p for p in clause)))
    return tuple(raw)


def decode_source(raw, limit):
    """Read an unlabelled complementary CNF with one opposite endpoint pair in its observed gauge."""
    from pnp_nae_energy import packets, Parities

    raw = tuple(map(tuple, raw))
    if any(len(row) > 3 for row in raw):
        return None, None, None
    packets_here = packets(raw)
    if not packets_here or any(len(row) not in (2, 3) for row in packets_here):
        return None, None, None
    names = sorted({abs(t) for row in raw for t in row})
    aliases = Parities(names)
    equalities = []
    ends = []
    rules = []
    for row in packets_here:
        pos = tuple(t for t in row if t > 0)
        neg = tuple(-t for t in row if t < 0)
        if len(row) == 2:
            if len(pos) == 1:
                aliases.join(pos[0], neg[0], False)
                equalities.append((pos[0], neg[0]))
            else:
                ends.append(tuple(map(abs, row)))
        elif len(pos) == 1:
            rules.append((pos[0], neg))
        elif len(neg) == 1:
            rules.append((neg[0], pos))
        else:
            return None, None, None
    grouped = {v: aliases.locate(v)[0] for v in names}
    pins = {tuple(sorted((grouped[s], grouped[t]))) for s, t in ends}
    if len(pins) != 1:
        return None, None, None
    s, t = pins.pop()
    if s == t:
        return False, None, Result(False, {}, "opposite aliases")
    # An equality row can point either way. Contracting it prematurely can
    # create a directed cycle even when the observed source has an acyclic presentation.
    physical_pins = {tuple(sorted(pair)) for pair in ends}
    if equalities and len(physical_pins) == 1:
        low, high = next(iter(physical_pins))
        for reverse in (False, True):
            directed = [(v, (u,)) if reverse else (u, (v,)) for u, v in equalities]
            chart = Network.make([*rules, *directed], low, high, names)
            if topological_order(chart) is None:
                continue
            result = solve_network(chart, limit)
            if result.answer is not None:
                word = (
                    read_original(raw, result.values, {v: v for v in names})
                    if result.answer
                    else None
                )
                return result.answer, word, result
    net = Network.make(
        [(grouped[v], [grouped[p] for p in row]) for v, row in rules],
        s,
        t,
        grouped.values(),
    )
    result = solve_network(net, limit)
    if result.answer is not True:
        return result.answer, None, result
    return True, read_original(raw, result.values, grouped), result


def cli():
    import argparse
    from pathlib import Path
    from pnp_median_frame import dimacs

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--compile", choices=("one-head", "depth-one"))
    parser.add_argument(
        "--exact",
        action="store_true",
        help="allow unrestricted search on the compiled scalar field",
    )
    parser.add_argument("--budget", type=int, default=1024)
    parser.add_argument(
        "--radius",
        action="store_true",
        help="compute the optimal scalar residual on the compiled field",
    )
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    raw = dimacs(args.source)
    if args.compile or args.radius or args.exact:
        net, terms = compile_source(raw, shallow=args.compile == "depth-one")
        if args.radius:
            optimum = exact_radius(net, None if args.exact else args.budget)
            if optimum is None:
                print("DEFER")
                return
            radius, field, _ = optimum
            print("radius", radius)
            if args.witness and not radius:
                print("v", *read_original(raw, round_gap(net, field), terms), 0)
            return
        result = solve_network(net, args.budget, exact=args.exact)
        answer = result.answer
        word = read_original(raw, result.values, terms) if answer else None
    else:
        answer, word, result = decode_source(raw, args.budget)
    print({True: "SAT", False: "UNSAT", None: "DEFER"}[answer])
    if args.witness and word is not None:
        print("v", *word, 0)


if __name__ == "__main__":
    cli()
