"""Decide the zero of a nonnegative original-input energy by complementary minimum cuts."""
import argparse
import json
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path

from pnp_cut_energy import box_energy, clause_energy
from pnp_median_frame import dimacs, two_sat


class DoubleCut:
    def __init__(self, energy):
        self.n = n = len(energy.linear)
        self.source, self.sink = 2 * n, 2 * n + 1
        self.offset = 2 * energy.constant
        arcs = defaultdict(int)
        unary = [0] * (2 * n)

        def negative_pair(i, j, weight):
            arcs[i, j] += weight
            unary[i] -= weight

        for i, a in enumerate(energy.linear):
            self.offset += a
            unary[i] += a
            unary[n + i] -= a
        for (i, j), b in energy.pairs.items():
            if b < 0:
                self.offset += b
                unary[n + i] -= b
                unary[n + j] -= b
                negative_pair(i, j, -b)
                negative_pair(n + i, n + j, -b)
            elif b > 0:
                unary[i] += b
                unary[j] += b
                negative_pair(i, n + j, b)
                negative_pair(j, n + i, b)
        for i, a in enumerate(unary):
            if a > 0:
                arcs[i, self.sink] += a
            elif a < 0:
                self.offset += a
                arcs[self.source, i] -= a
        self.arcs = arcs
        self.pin_weight = 1 + sum(arcs.values())

    def minimum(self, pins):
        residual = [defaultdict(int) for _ in range(self.sink + 1)]
        for (a, b), capacity in self.arcs.items():
            residual[a][b] += capacity
        for i, bit in pins.items():
            yes, no = (i, self.n + i) if bit else (self.n + i, i)
            residual[self.source][yes] += self.pin_weight
            residual[no][self.sink] += self.pin_weight
        value = self.offset
        while True:
            parent = {self.source: self.source}
            queue = deque(parent)
            while queue and self.sink not in parent:
                a = queue.popleft()
                for b, remaining in residual[a].items():
                    if remaining > 0 and b not in parent:
                        parent[b] = a
                        queue.append(b)
            if self.sink not in parent:
                return value, parent.keys(), residual
            path = []
            b = self.sink
            while b != self.source:
                a = parent[b]
                path.append((a, b))
                b = a
            amount = min(residual[a][b] for a, b in path)
            value += amount
            for a, b in path:
                residual[a][b] -= amount
                residual[b][a] += amount

    def compatible(self, residual):
        """An optimal cut is a closed source set. Impose complementarity on that whole minimum face."""
        def literal(v):
            if v < self.n:
                return v + 1
            if v < 2 * self.n:
                return -(v - self.n + 1)
            return self.n + 1 if v == self.source else -(self.n + 1)

        clauses = [(self.n + 1,)]
        for a, row in enumerate(residual):
            for b, capacity in row.items():
                if capacity:
                    clauses.append((-literal(a), literal(b)))
        answer = two_sat(clauses)
        if answer is None:
            return None
        return tuple(answer.get(i + 1, 0) for i in range(self.n))


@dataclass
class Decision:
    answer: object
    word: object
    lower: int
    cuts: int
    forks: int
    fixed: int


def decide(energy, cut_limit=None, log_gap=1, target=0, size_hint=0):
    """The lower bound uses doubled integer units. Every genuine fork increases it on both sides."""
    if cut_limit is not None and cut_limit < 1 or log_gap < 0:
        raise ValueError("invalid cut budget")
    graph = DoubleCut(energy)
    root = graph.minimum({})
    threshold = 2 * target
    size = max(size_hint, 2 + graph.n + len(graph.arcs))
    gap = max(0, threshold - root[0])
    if cut_limit is None:
        if gap <= log_gap * (size.bit_length() - 1):
            cut_limit = max(64, 6 * (graph.n + 1) * (1 << gap))
        else:
            cut_limit = 64
    calls, forks, fixed = 1, 0, 0
    degrees = [abs(v) for v in energy.linear]
    for (i, j), weight in energy.pairs.items():
        degrees[i] += abs(weight)
        degrees[j] += abs(weight)
    order = sorted(range(graph.n), key=lambda i: (-degrees[i], i))

    def result(answer, word=None):
        return Decision(answer, word, root[0], calls, forks, fixed)

    pending = [({}, root)]
    while pending:
        pins, (bound, side, residual) = pending.pop()
        if bound > threshold:
            continue
        if bound == threshold:
            word = graph.compatible(residual)
            if word is None:
                continue
            if energy.value(word) != target or any(word[i] != b for i, b in pins.items()):
                raise ArithmeticError("compatible minimum failed its original polynomial")
            return result(True, word)
        trial = tuple(int(i in side) if i in side or i + graph.n in side else pins.get(i, 0)
                      for i in range(graph.n))
        if energy.value(trial) <= target:
            return result(True, trial)
        determined = {i: int(i in side) for i in order if i not in pins
                      and (i in side) != (i + graph.n in side)}
        if determined:
            fixed += len(determined)
            pins = {**pins, **determined}
            # This very same optimum respects the new pins. Reuse its numeric bound only.
            if calls >= cut_limit:
                return result(None)
            next_cut = graph.minimum(pins)
            calls += 1
            if next_cut[0] != bound:
                raise ArithmeticError("persistent pins changed the cut bound")
            pending.append((pins, next_cut))
            continue
        i = next((i for i in order if i not in pins), None)
        if i is None:
            raise ArithmeticError("fully pinned cut differs from the original word")
        children = []
        for b in (0, 1):
            if calls >= cut_limit:
                return result(None)
            more = {**pins, i: b}
            child = graph.minimum(more)
            calls += 1
            if child[0] < bound:
                raise ArithmeticError("pinning lowered the cut minimum")
            if child[0] == bound:
                fixed += 1
                pending.append((more, child))
                break
            if child[0] <= threshold:
                children.append((more, child))
        else:
            forks += 1
            pending.extend(reversed(children))
    return result(False)


def solve_raw(raw, cut_limit=None, log_gap=1, size_hint=0):
    raw = tuple(map(tuple, raw))
    names, energy = clause_energy(raw)
    input_size = 2 + sum(1 + sum(2 + abs(v).bit_length() for v in row) for row in raw)
    answer = decide(energy.normalize(), cut_limit, log_gap, size_hint=max(input_size, size_hint))
    if answer.answer is True:
        answer.word = tuple(v if answer.word[i] else -v for i, v in enumerate(names))
        selected = set(answer.word)
        if not all(any(v in selected for v in row) for row in raw):
            raise ArithmeticError("cut assignment failed an original clause")
    return answer


def solve_box(n, rows, cut_limit=None, log_gap=1):
    rows = list(rows)
    chart = box_energy(n, rows)
    if chart is None:
        return Decision(False, None, 1, 0, 0, 0)
    answer = decide(chart.energy.normalize(), cut_limit, log_gap)
    if answer.answer is True:
        answer.word = chart.lift(answer.word)
        if not all(sum(a * answer.word[i] for i, a in row.items()) == b for row, b in rows):
            raise ArithmeticError("cut assignment failed an original affine equation")
    return answer


def components(raw, selected):
    """Actual remaining clauses after one literal is set true, grouped by their common names."""
    groups = []
    parent = {}
    def root(v):
        parent.setdefault(v, v)
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for row in raw:
        if selected in row or any(-v in row for v in row):
            continue
        rest = tuple(v for v in row if v != -selected)
        if not rest:
            return [([()], set())]
        head = root(abs(rest[0]))
        for v in rest[1:]:
            parent[root(abs(v))] = head
        groups.append(rest)
    parts = {}
    for row in groups:
        lines, names = parts.setdefault(root(abs(row[0])), ([], set()))
        lines.append(row)
        names.update(map(abs, row))
    return sorted(parts.values(), key=lambda block: len(block[0]))


def solve_separated(raw, cut_limit=None, log_gap=1):
    """Try actual name pins. Every surviving independent component pays only its own cut deficit."""
    raw = tuple(map(tuple, raw))
    if cut_limit is not None and cut_limit < 1 or log_gap < 0:
        raise ValueError("invalid cut budget")
    names, energy = clause_energy(raw)
    graph = DoubleCut(energy.normalize())
    input_size = 2 + sum(1 + sum(2 + abs(v).bit_length() for v in row) for row in raw)
    root_bound = graph.minimum({})[0]
    cuts, forks, fixed = 1, 0, 0
    def result(answer, word=None):
        return Decision(answer, word, root_bound, cuts, forks, fixed)
    degrees = dict.fromkeys(names, 0)
    for row in raw:
        for v in row:
            degrees[abs(v)] += 1
    # Include the unpinned disconnected case, even when a formula has no actual names.
    for key in [0, *sorted(names, key=lambda i: (-degrees[i], i))]:
        faces = [(s, components(raw, s)) for s in ((key, -key) if key else (0,))]
        if key and all(len(parts) == 1 and parts[0][1] for _, parts in faces):
            continue
        if not key and len(faces[0][1]) == 1 and faces[0][1][0][1] and names:
            continue
        all_false = True
        for s, parts in faces:
            unknown, ruled_out = False, False
            ones = {s} if s > 0 else set()
            for rows, active in parts:
                if not active:
                    ruled_out = True
                    break
                remaining = None if cut_limit is None else cut_limit - cuts
                if remaining is not None and remaining < 1:
                    return result(None)
                check = solve_raw(rows, remaining, log_gap, size_hint=input_size)
                cuts += check.cuts
                forks += check.forks
                fixed += check.fixed
                if check.answer is False:
                    ruled_out = True
                    break
                if check.answer is None:
                    unknown = True
                else:
                    ones.update(v for v in check.word if v > 0)
            if not ruled_out:
                all_false = False
                if not unknown:
                    word = tuple(v if v in ones else -v for v in names)
                    labels = set(word)
                    if not all(any(v in labels for v in row) for row in raw):
                        raise ArithmeticError("component words failed to lift to the original formula")
                    return result(True, word)
        if all_false:
            return result(False)
    remaining = None if cut_limit is None else cut_limit - cuts
    if remaining is not None and remaining < 1:
        return result(None)
    direct = solve_raw(raw, remaining, log_gap)
    cuts += direct.cuts
    forks += direct.forks
    fixed += direct.fixed
    return result(direct.answer, direct.word)


def separated_certificate(raw):
    """Discharge a source pin on each of two local refutations and replay every step on the raw clauses."""
    from pnp_choice_proof import certificate

    raw = tuple(map(tuple, raw))
    counts = defaultdict(int)
    for row in raw:
        for v in row:
            counts[abs(v)] += 1
    original = [[[abs(v), v > 0] for v in row] for row in raw]
    for key in sorted(counts, key=lambda v: (-counts[v], v)):
        steps, units = [], []
        for pin in (key, -key):
            indices = {}
            for i, row in enumerate(raw):
                if pin not in row and not any(-v in row for v in row):
                    indices.setdefault(tuple(v for v in row if v != -pin), i)
            for rows, active in components(raw, pin):
                if active and solve_raw(rows, 64).answer is not False:
                    continue
                local = certificate(rows, complementary=True)
                if local is None:
                    continue
                remap = [indices[row] for row in rows]
                guard = [abs(pin), pin < 0]
                if () in rows:
                    steps.append([[guard], [remap[rows.index(())]]])
                else:
                    if not local["steps"] or local["steps"][-1][0]:
                        continue
                    for clause, trace in local["steps"]:
                        path = [remap[j] for j in trace]
                        remap.append(len(raw) + len(steps))
                        steps.append([[guard, *clause], path])
                units.append(len(raw) + len(steps) - 1)
                break
            else:
                break
        if len(units) == 2:
            return {"formula": original, "ones": None, "steps": [*steps, [[], units]]}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--box", action="store_true", help="use the projected integer-box energy")
    mode.add_argument("--split", action="store_true", help="try a source pin and solve each surviving connected component")
    parser.add_argument("--cut-limit", type=int, help="optional absolute maximum number of flow solves")
    parser.add_argument("--log-gap", type=int, default=1, help="fixed logarithmic doubled-gap budget multiplier")
    parser.add_argument("--witness", action="store_true")
    parser.add_argument("--certificate", type=Path, help="write a model or a supported original-clause propagation proof")
    args = parser.parse_args()
    if args.certificate is not None and args.certificate.resolve() == args.source.resolve():
        parser.error("source and certificate must differ")
    raw = dimacs(args.source)
    if args.box:
        from pnp_lattice_fibres import raw_system

        names, n, rows = raw_system(raw)
        r = solve_box(n, rows, args.cut_limit, args.log_gap)
        if r.answer is True:
            r.word = tuple(v if r.word[i] else -v for i, v in enumerate(names))
            selected = set(r.word)
            if not all(any(v in selected for v in row) for row in raw):
                raise ArithmeticError("box word failed original clauses")
    elif args.split:
        r = solve_separated(raw, args.cut_limit, args.log_gap)
    else:
        r = solve_raw(raw, args.cut_limit, args.log_gap)
    print({True: "SAT", False: "UNSAT", None: "UNRESOLVED"}[r.answer])
    print("doubled lower bound", r.lower, "cuts", r.cuts, "strict forks", r.forks, "persistent bits", r.fixed)
    if args.witness and r.word is not None:
        print("v", *r.word, 0)
    if args.certificate is not None:
        from pnp_choice_proof import certificate

        proof = separated_certificate(raw) if args.split and r.answer is False else None
        if proof is None and r.answer is not None:
            proof = certificate(raw, r.word, complementary=True)
        if proof is None:
            print("no original-clause certificate within the generation budget")
        else:
            args.certificate.write_text(json.dumps(proof, separators=(",", ":")) + "\n", encoding="utf8")
            print("saved certificate", args.certificate)


if __name__ == "__main__":
    main()
