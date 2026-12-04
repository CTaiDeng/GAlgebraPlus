"""Complete common-coordinate recognition for relations on at most three affine observations."""
from itertools import combinations, product
import argparse
import sys
import json
from pathlib import Path


def echelon(rows):
    """Rows are (dense F2 mask, affine right hand side)."""
    pivots = {}
    ok = True
    for mask, bit in rows:
        for pivot in sorted(pivots, reverse=True):
            if mask >> pivot & 1:
                row, rhs = pivots[pivot]
                mask ^= row
                bit ^= rhs
        if mask:
            pivots[mask.bit_length() - 1] = mask, bit
        elif bit:
            ok = False
    return pivots, ok


def reduce_row(pivots, mask, bit=0):
    for pivot in sorted(pivots, reverse=True):
        if mask >> pivot & 1:
            row, rhs = pivots[pivot]
            mask ^= row
            bit ^= rhs
    return mask, bit


def lift(rows):
    pivots, ok = echelon(rows)
    assert ok
    word = 0
    for pivot, (mask, rhs) in sorted(pivots.items()):
        word |= (((mask & word).bit_count() & 1) ^ rhs) << pivot
    return word


def rank(vectors):
    return len(echelon((v, 0) for v in vectors)[0])


def basis(space):
    return tuple(sorted(v for v, _ in echelon((v, 0) for v in sorted(space))[0].values()))


def span(rows):
    values = {0}
    for v in rows:
        values |= {s ^ v for s in values}
    return frozenset(values)


def read(word, axes):
    return sum(((word & v).bit_count() & 1) << i for i, v in enumerate(axes))


def vector(axes, mask):
    value = 0
    for i, v in enumerate(axes):
        if mask >> i & 1:
            value ^= v
    return value


def compile_raw(raw, rounds=None):
    names = list(dict.fromkeys(abs(t) for c in raw for t in c))
    numbering = {name: 1 << j for j, name in enumerate(names)}
    high_rows, laws, selected = {}, [], []
    for clause in raw:
        if len(clause) > 3 or 0 in clause:
            raise ValueError("expected nonzero signed literals and at most three per clause")
        terms = {0}
        for t in clause:
            v = numbering[abs(t)]
            raised = set()
            for s in terms:
                raised.symmetric_difference_update([s | v])
            terms = (terms ^ raised) if t > 0 else raised
        high = frozenset(s for s in terms if s.bit_count() > 1)
        low = sum(s for s in terms if s.bit_count() == 1)
        offset = int(0 in terms)
        while high and max(high) in high_rows:
            h, a, b = high_rows[max(high)]
            high, low, offset = high ^ h, low ^ a, offset ^ b
        if high:
            high_rows[max(high)] = high, low, offset
            selected.append([(numbering[abs(t)], bool(t < 0)) for t in clause])
        else:
            laws.append((low, offset))
    base, ok = echelon(laws)
    groups, originals = {}, {}
    if ok:
        for face in selected:
            reduced, active = echelon(reduce_row(base, v, b) for v, b in face)
            if active:
                space = span(v for v, _ in reduced.values())
                label = read(lift(reduced.values()), basis(space))
                groups.setdefault(space, set()).add(label)
                if rounds is not None:
                    originals.setdefault(space, []).append(face)
    return names, base, ok, normalize(groups, rounds, originals)


def face_at(axes, word):
    return [(v, bool(word >> i & 1)) for i, v in enumerate(axes)]


def normalize(groups, rounds=None, originals=None):
    """Take full periods and regroup coincident quotients, with at most three strict drops per atom."""
    while True:
        out, next_faces, moves = {}, {}, []
        progress = False
        for space, bad in groups.items():
            if not bad:
                continue
            old = basis(space)
            periods = [d for d in range(len(space)) if all((w ^ d) in bad for w in bad)]
            normals = [vector(old, v) for v in range(len(space))
                       if all((v & d).bit_count() % 2 == 0 for d in periods)]
            essential = span(normals)
            new = basis(essential)
            target = out.setdefault(essential, set())
            projected = {read(lift((v, w >> i & 1) for i, v in enumerate(old)), new) for w in bad}
            target.update(projected)
            if rounds is not None:
                after = [face_at(new, w) for w in sorted(projected)]
                moves.append(dict(axes=old, before=originals[space], after=after))
                next_faces.setdefault(essential, []).extend(after)
            progress |= essential != space
        if rounds is not None:
            rounds.append(moves)
            originals = next_faces
        if not progress:
            return out
        groups = out


def two_sat(clauses):
    """Iterative Kosaraju on signed positive variable identifiers, including unit clauses."""
    graph, back = {}, {}
    def link(a, b):
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, [])
        back.setdefault(b, []).append(a)
        back.setdefault(a, [])
    for c in clauses:
        if not c:
            return None
        if len(c) > 2:
            raise ValueError("expected binary constraint")
        a, b = c[0], c[-1]
        link(-a, b)
        link(-b, a)
    seen, order = set(), []
    for root in graph:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, 0)]
        while stack:
            node, i = stack[-1]
            if i == len(graph[node]):
                order.append(node)
                stack.pop()
                continue
            v = graph[node][i]
            stack[-1] = (node, i+1)
            if v not in seen:
                seen.add(v)
                stack.append((v, 0))
    component = {}
    for i, root in enumerate(reversed(order)):
        if root in component:
            continue
        stack = [root]
        component[root] = i
        while stack:
            for v in back[stack.pop()]:
                if v not in component:
                    component[v] = i
                    stack.append(v)
    assignment = {}
    for i in graph:
        if i > 0:
            if component[i] == component[-i]:
                return None
            assignment[i] = int(component[i] > component[-i])
    assert all(any(assignment[abs(l)] == (l>0) for l in c) for c in clauses)
    return assignment


def binary_shadow(axes, allowed):
    """Return exact unary and binary constraints on axes, or None for an inexact shadow."""
    if not allowed:
        return [()]
    clauses = []
    for size in (1,2):
        for indices in combinations(range(len(axes)), size):
            for bits in product((0,1), repeat=size):
                if not any(all(w >> i & 1 == b for i,b in zip(indices,bits)) for w in allowed):
                    clauses.append(tuple(v if not b else -v for v,b in zip((axes[i] for i in indices),bits)))
    index = {v:i for i,v in enumerate(axes)}
    for w in range(1 << len(axes)):
        if (w in allowed) != all(any((w >> index[abs(l)] & 1) == (l>0) for l in c) for c in clauses):
            return None
    return clauses


def intersect_family(spaces):
    family = {frozenset([0])}
    for space in spaces:
        family |= {space} | {r & space for r in family}
    return sorted(family, key=lambda s:(len(s), sorted(s)))


def compatible_options(space, family):
    dim = len(space).bit_length()-1
    lowers = [t for t in family if t < space]
    return [tuple(b) for b in combinations(sorted(space-{0}), dim)
            if span(b)==space and all(span(v for v in b if v in t)==t for t in lowers)]


def geometry(family):
    """Independent complements are necessary and sufficient, whatever their local representatives."""
    axes = []
    for s in family:
        lower = span(v for t in family if t < s for v in t)
        for v in sorted(s):
            if v not in lower:
                axes.append(v)
                lower |= {z^v for z in lower}
    return len(axes) == rank(axes)


def chart(groups, rounds=None):
    family = intersect_family(groups)
    if not geometry(family):
        return None
    options = {s:compatible_options(s, family) for s in family}
    planes = [s for s in family if len(s)==4 and len(options[s])>1]
    ids = {s:i+1 for i,s in enumerate(planes)}
    free = {s:set(range(3)) for s in planes if len(options[s])==3}
    requirements, bank = [], {}
    for s,bad in groups.items():
        old = basis(s)
        good_words = [lift((v,w>>i & 1) for i,v in enumerate(old))
                      for w in range(len(s)) if w not in bad]
        shared = [p for p in planes if p<=s]
        assert len(shared)<=2 and (len(shared)<2 or all(len(options[p])==2 for p in shared))
        choices = {}
        for local in options[s]:
            shadow = binary_shadow(local, {read(w,local) for w in good_words})
            if shadow is None:
                continue
            tag = tuple(options[p].index(tuple(v for v in local if v in p)) for p in shared)
            choices[tag] = (local,shadow)
        if not choices:
            return None
        bank[s] = shared, choices
        if shared and shared[0] in free:
            assert len(shared)==1
            free[shared[0]].intersection_update(k[0] for k in choices)
        else:
            for bits in product((0,1),repeat=len(shared)):
                if bits not in choices:
                    requirements.append(tuple(ids[p] if not b else -ids[p] for p,b in zip(shared,bits)))
    assignment = two_sat(requirements)
    if assignment is None or any(not vals for vals in free.values()):
        return None
    selected = {s:min(free[s]) if s in free else assignment.get(ids[s],0) for s in planes}
    all_axes, rows, moves = set(), [], []
    for s,(shared,choices) in bank.items():
        local, shadow = choices[tuple(selected[p] for p in shared)]
        all_axes.update(local)
        rows.extend(shadow)
        if rounds is not None:
            before = [face_at(basis(s), w) for w in sorted(groups[s])]
            after = [[(abs(lit), lit<0) for lit in clause] for clause in shadow]
            moves.append(dict(axes=local, before=before, after=after))
    if rounds is not None:
        rounds.append(moves)
    assert rank(all_axes)==len(all_axes)
    return sorted(all_axes),rows


def decide(raw, rounds=None):
    names, base, ok, groups = compile_raw(raw, rounds)
    if not ok:
        return False, None
    proposal = chart(groups, rounds)
    if proposal is None:
        return None, None
    axes, projected = proposal
    solution = two_sat(projected)
    if solution is None:
        return False, None
    word = lift([*base.values(), *((v,solution.get(v,0)) for v in axes)])
    model = {v:(word >> i & 1) for i,v in enumerate(names)}
    assert all(any(model[abs(t)]==(t>0) for t in c) for c in raw)
    return True, model


def dimacs(path):
    raw, clause = [], []
    header = None
    with path.open(encoding="utf-8") as src:
        for line in src:
            fields = line.split()
            if not fields or fields[0] == "c":
                continue
            if fields[0] == "p":
                if header is not None or raw or clause or len(fields) != 4 or fields[1] != "cnf":
                    raise ValueError("expected one DIMACS p cnf header before all clauses")
                header = tuple(map(int, fields[2:]))
                if min(header) < 0:
                    raise ValueError("negative DIMACS size")
                continue
            for token in fields:
                lit = int(token)
                if lit:
                    if header and abs(lit) > header[0]:
                        raise ValueError("variable exceeds declared DIMACS range")
                    clause.append(lit)
                    if len(clause) > 3:
                        raise ValueError("clause exceeds width three")
                else:
                    raw.append(tuple(clause))
                    clause = []
    if clause or (header and len(raw) != header[1]):
        raise ValueError("unterminated clause or incorrect DIMACS clause count")
    return raw


def certificate(raw, rounds, model):
    return dict(formula=[[(abs(l), l>0) for l in c] for c in raw],
                receipt=dict(rounds=rounds, ones=None if model is None else sorted(v for v,b in model.items() if b)))


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="DIMACS with clauses of width at most three")
    parser.add_argument("--receipt", type=Path, help="save a new, directly replayable Lean receipt for a verdict")
    args = parser.parse_args()
    raw = dimacs(args.source)
    rounds = [] if args.receipt else None
    result, model = decide(raw, rounds)
    if result is None:
        print("UNRESOLVED")
        return
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
            json.dump(certificate(raw, rounds, model), out, separators=(",",":"))
            out.write("\n")
    print("SAT" if result else "UNSAT")


if __name__ == "__main__":
    main()
