"""Two-terminal interval equations, their exact scalar cost, and substitution in the original source."""

from collections import defaultdict, deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
from pnp_interval_field import Network, Result, residual
from pnp_nae_energy import Parities


def pair(u, v):
    return (u, v) if u < v else (v, u)


def anchored_rows(net):
    """Collect exactly witnessed absolute-difference rows and opposite-end observations."""
    s, t = net.low, net.high
    rows = set(net.rows())
    covered = set()
    near = set()
    far = set()
    for v, parents in rows:
        if len(parents) == 1:
            near.add(pair(v, parents[0]))
            covered.add((v, parents))
            continue
        a, b = parents
        if v not in (s, t) and (a in (s, t) or b in (s, t)):
            p = b if a in (s, t) else a
            if p not in (s, t):
                lo = (v, pair(s, p))
                hi = (v, pair(t, p))
                if lo in rows and hi in rows:
                    near.add(pair(v, p))
                    covered.update((lo, hi))
            elif parents == pair(s, t):
                # Every field in [0,1] lies in this interval.
                covered.add((v, parents))
        if v in (s, t):
            ends = {(e, parents) for e in (s, t) if e not in parents}
            if ends <= rows:
                far.add(parents)
                covered.update(ends)
    return near, far, covered == rows


def bits_with(net, near, far):
    ds = Parities(net.parents)
    for different, edges in ((0, near), (1, [*far, (net.low, net.high)])):
        for a, b in edges:
            if not ds.join(a, b, different):
                return None
    root, offset = ds.locate(net.low)
    return {
        v: (bit ^ (offset if name == root else 0))
        for v in net.parents
        for name, bit in [ds.locate(v)]
    }


def anchored_read(net):
    near, far, complete = anchored_rows(net)
    values = bits_with(net, near, far)
    if values is None:
        return Result(False, {}, "opposite interval endpoints")
    if net.accepts(values):
        return Result(True, values, "opposite interval endpoints")
    if complete:
        raise ArithmeticError("complete parity chart failed a source interval")
    return Result(None, {}, "partial endpoint chart")


def distances(edges, names, starts):
    graph = {v: set() for v in names}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    result = {}
    for start in starts:
        seen = {start: 0}
        todo = deque([start])
        while todo:
            v = todo.popleft()
            for u in graph[v]:
                if u not in seen:
                    seen[u] = seen[v] + 1
                    todo.append(u)
        result[start] = seen
    return result


def anchored_radius(net):
    """Exact optimum and one realizing field when the original row cover is complete."""
    near, far, complete = anchored_rows(net)
    if not complete:
        return None
    bits = bits_with(net, near, far)
    if bits is not None:
        if not net.accepts(bits):
            raise ArithmeticError("Boolean readback")
        return Fraction(0), bits
    s, t = net.low, net.high
    marks = {s, t} | {v for e in far for v in e}
    dist = distances(near, net.parents, marks)
    allowance = {p: int(p not in (s, t)) for p in marks}
    gaps = sorted(
        (dist[a][b] + allowance[a] + allowance[b], a, b)
        for a, b in combinations(sorted(marks), 2)
        if b in dist[a]
    )

    def labels(k):
        ds = Parities(marks)
        if not ds.join(s, t, 1):
            return None
        for a, b in far:
            if not ds.join(a, b, 1):
                return None
        for gap, a, b in gaps:
            if gap >= k:
                break
            if not ds.join(a, b, 0):
                return None
        root, flip = ds.locate(s)
        return {
            v: (off ^ (flip if name == root else 0))
            for v in marks
            for name, off in [ds.locate(v)]
        }

    if pair(s, t) in near:
        answer = Fraction(1)
        field = {v: Fraction(1, 2) for v in net.parents}
        field.update({s: 0, t: 1})
    else:
        left, right = 2, len(net.parents) - 1
        while left < right:
            k = (left + right + 1) // 2
            if labels(k) is None:
                right = k - 1
            else:
                left = k
        if left == 2:
            answer = Fraction(1, 2)
            field = {v: answer for v in net.parents}
            field.update({s: 0, t: 1})
        else:
            k = left
            col = labels(k)
            answer = Fraction(1, k)
            high = [(v, k - allowance[v]) for v in marks if col[v]]
            field = {
                v: Fraction(
                    max(
                        [0] + [bound - dist[u][v] for u, bound in high if v in dist[u]]
                    ),
                    k,
                )
                for v in net.parents
            }
    if residual(net, field) != answer:
        raise ArithmeticError("Lipschitz extension missed its certified optimum")
    return answer, field


def compose(parts, s, t):
    """Glue independently solved patches on named ports. Verify every overlap before using the quotient."""
    ports = {s, t} | {a for net in parts for a in (net.low, net.high)}
    interior = set()
    entries = []
    rows = []
    adj = {v: [] for v in ports}
    for net in parts:
        local = set(net.parents) - {net.low, net.high}
        if local & (interior | ports):
            raise ValueError("patches may share only declared ports")
        interior.update(local)
        rows.extend(net.rows())
        record = anchored_radius(net)
        if record is None:
            raise ValueError("patch has no complete anchored row cover")
        r, h = record
        u, v = net.low, net.high
        if r:
            length = 1 / r
            adj[u].append((length, v))
            adj[v].append((length, u))
        entries.append((net, h))
    d = {s: 0}
    heap = [(0, s)]
    while heap:
        val, v = heappop(heap)
        if val != d[v]:
            continue
        for length, u in adj[v]:
            cost = val + length
            if u not in d or cost < d[u]:
                d[u] = cost
                heappush(heap, (cost, u))
    if t not in d:
        optimum = Fraction(0)
        field = {v: int(v not in d) for v in ports}
    else:
        scale = d[t]
        optimum = 1 / scale
        field = {v: min(d.get(v, scale), scale) / scale for v in ports}
    for net, h in entries:
        lo, hi = field[net.low], field[net.high]
        field.update(
            {v: lo + (hi - lo) * value for v, value in h.items() if v not in ports}
        )
    whole = Network.make(rows, s, t, ports | interior)
    if residual(whole, field) != optimum:
        raise ArithmeticError("two-terminal distance substitution failed")
    return optimum, field


def consequences(net):
    """If the named pair is opposite, every listed equal or opposite pair is forced."""
    hinges = defaultdict(set)
    heads = defaultdict(set)
    for h, ps in net.rows():
        if len(ps) == 2:
            a, b = ps
            hinges[h, a].add(b)
            hinges[h, b].add(a)
            heads[ps].add(h)
    rules = defaultdict(set)
    for (h, p), others in hinges.items():
        for uv in combinations(sorted(others), 2):
            rules[uv].add((*pair(h, p), 0))
    for (a, b), group in heads.items():
        for uv in combinations(sorted(group), 2):
            rules[uv].add((a, b, 1))
    return rules


def collapse(net):
    """Write back equality only after an inconsistent opposite-pair test. Return the common coordinate map."""
    source = net
    aliases = {v: v for v in net.parents}
    merges = 0
    while True:
        global_ds = Parities(net.parents)
        for h, row in net.rows():
            if len(row) == 1:
                global_ds.join(h, row[0], 0)
        rules = consequences(net)
        for (u, v), tests in rules.items():
            if len(tests) < 2:
                continue
            touched = {u, v} | {q for a, b, _ in tests for q in (a, b)}
            trial = Parities(touched)
            trial.join(u, v, 1)
            if any(not trial.join(a, b, r) for a, b, r in tests):
                global_ds.join(u, v, 0)
        grouped = {v: global_ds.locate(v)[0] for v in net.parents}
        new_names = set(grouped.values())
        if len(new_names) == len(net.parents):
            return net, aliases, merges
        merges += len(net.parents) - len(new_names)
        aliases = {v: grouped[u] for v, u in aliases.items()}
        s, t = aliases[source.low], aliases[source.high]
        if s == t:
            return None, aliases, merges
        net = Network.make(
            [(grouped[h], [grouped[v] for v in row]) for h, row in net.rows()],
            s,
            t,
            new_names,
        )


def private_pieces(net, u, v):
    """Components left by a proposed two-port interface; retain original query vertices on the outside."""
    dirs = {x: [] for x in net.parents if x not in (u, v)}
    rows = net.rows()
    for idx, (h, ps) in enumerate(rows):
        for x in (h, *ps):
            if x in dirs:
                dirs[x].append(idx)
    seen = set()
    for init in dirs:
        if init in seen:
            continue
        comp = {init}
        ids = set()
        todo = [init]
        seen.add(init)
        while todo:
            x = todo.pop()
            for i in dirs[x]:
                if i in ids:
                    continue
                ids.add(i)
                h, ps = rows[i]
                for y in (h, *ps):
                    if y in dirs and y not in seen:
                        seen.add(y)
                        comp.add(y)
                        todo.append(y)
        if {net.low, net.high} & comp or not ids:
            continue
        body = [rows[i] for i in sorted(ids)]
        yield comp, body


def parallel_read(net):
    s, t = net.low, net.high
    model = {v: int(v == t) for v in net.parents}
    undecided = False
    for comp, body in private_pieces(net, s, t):
        touched = {w for h, ps in body for w in (h, *ps)}
        if s not in touched or t not in touched:
            for w in comp:
                model[w] = int(t in touched)
            continue
        chart = anchored_read(Network.make(body, s, t, comp))
        if chart.answer is False:
            return chart
        if chart.answer is None:
            undecided = True
        else:
            model.update(chart.values)
    if not undecided and net.accepts(model):
        return Result(True, model, "parallel interval ports")
    return Result(None, {}, "incomplete parallel interval ports")


def reduce_source(net, limit):
    """Bounded original-input entry. All absorbed interiors have a verified constant extension."""
    initial = net
    net, aliases, merged = collapse(net)
    if net is None:
        return Result(False, {}, "conditional equality of interval ports", merged)
    saved = []
    spent = 0
    while True:
        r = anchored_read(net)
        if r.answer is not None:
            break
        r = parallel_read(net)
        if r.answer is not None:
            break
        candidates = sorted(
            consequences(net).items(), key=lambda item: (-len(item[1]), item[0])
        )
        hit = False
        for (u, v), _ in candidates:
            if spent >= limit:
                break
            spent += 1
            for comp, body in private_pieces(net, u, v):
                view = Network.make(body, u, v, comp)
                # A single-port appendage may also be extended constantly.
                reached = {w for h, ps in body for w in (h, *ps)}
                if u not in reached or v not in reached:
                    joint = Result(
                        True,
                        {
                            w: int(w == v) if u in reached else int(w != u)
                            for w in view.parents
                        },
                        "one port",
                    )
                else:
                    joint = anchored_read(view)
                if joint.answer is None:
                    continue
                if joint.answer and not view.accepts(joint.values):
                    raise ArithmeticError("invalid private-patch witness")
                keep = set(net.parents) - comp
                removed = set(body)
                newrows = [row for row in net.rows() if row not in removed]
                if not joint.answer:
                    newrows.append((u, (v,)))
                net = Network.make(newrows, net.low, net.high, keep)
                saved.append((u, v, comp, joint.values))
                hit = True
                break
            if hit:
                break
        if not hit:
            break
    if r.answer is None and limit > 0 and (saved or merged):
        from pnp_interval_field import solve_network

        r = solve_network(net, limit, metric=False)
    if r.answer is None:
        return Result(None, {}, "metric chart deferred", spent)
    if not r.answer:
        return Result(
            False, {}, "conditional equality of interval ports", merged + len(saved)
        )
    bits = r.values.copy()
    for u, v, comp, local in reversed(saved):
        for w in comp:
            bits[w] = bits[u] if bits[u] == bits[v] else (bits[u] ^ local[w])
    values = {v: bits[p] for v, p in aliases.items()}
    if not initial.accepts(values):
        raise ArithmeticError("two-port lift failed an original row")
    return Result(
        True, values, "conditional equality of interval ports", merged + len(saved)
    )


def metric_cost(net, distance):
    """Check the pseudometric, then evaluate the exact anchored four-point bound and its scalar projection."""
    vs = tuple(net.parents)
    s, t = net.low, net.high
    if set(distance) != set(vs) or any(set(distance[i]) != set(vs) for i in vs):
        raise ValueError("distance table scope")
    d = {i: {j: Fraction(distance[i][j]) for j in vs} for i in vs}
    if any(d[i][i] for i in vs) or any(
        d[i][j] != d[j][i] or d[i][j] < 0 for i in vs for j in vs
    ):
        raise ValueError("symmetric nonnegative pseudometric required")
    if any(d[i][j] > d[i][k] + d[k][j] for i in vs for j in vs for k in vs):
        raise ValueError("triangle inequality")
    scale = d[s][t]
    if scale <= 0:
        raise ValueError("positive endpoint distance required")
    field = {v: (scale + d[s][v] - d[t][v]) / (2 * scale) for v in vs}
    bound = Fraction(0)
    for v, parents in net.rows():
        a, b = parents[0], parents[-1]
        excess = d[a][v] + d[v][b] - d[a][b]
        defect = max(
            [0]
            + [
                d[a][b] + d[k][v] - max(d[a][v] + d[k][b], d[b][v] + d[k][a])
                for k in (s, t)
            ]
        )
        bound = max(bound, (excess + defect) / (2 * scale))
    if residual(net, field) > bound:
        raise ArithmeticError("four-point projection")
    return bound, field


def cut_coordinate_read(net, coordinates):
    """Read a common Boolean field from thresholds of explicit rational L1 coordinates."""
    names = tuple(net.parents)
    if set(coordinates) != set(names):
        raise ValueError("coordinate table scope")
    points = {v: tuple(map(Fraction, coordinates[v])) for v in names}
    width = len(points[net.low])
    if any(len(p) != width for p in points.values()):
        raise ValueError("coordinate widths must agree")
    rows = net.rows()
    trials = 0
    separation = Fraction(0)
    excess = Fraction(0)
    for j in range(width):
        values = {v: points[v][j] for v in names}
        start, end = values[net.low], values[net.high]
        separation += abs(end - start)
        for v, ps in rows:
            a, b = sorted((values[ps[0]], values[ps[-1]]))
            excess += max(0, a - values[v], values[v] - b)
        for level in sorted(
            {x for x in values.values() if min(start, end) < x <= max(start, end)}
        ):
            bits = {v: int((x >= level) != (start >= level)) for v, x in values.items()}
            trials += 1
            if net.accepts(bits):
                return Result(True, bits, "coordinate cut", trials)
    if excess < separation:
        raise ArithmeticError("all coordinate cuts failed the integrated source bound")
    return Result(None, {}, "no common coordinate cut", trials)
