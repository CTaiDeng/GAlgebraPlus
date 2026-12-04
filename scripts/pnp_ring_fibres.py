"""Read a quadratic root by decomposing its polar form, without bank labels or a multiplication table."""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys
from typing import Optional

import pnp_quadratic_fibres as quadratic
from pnp_field_pencil import Span, apply, indices, inverse
from pnp_polar_algebra import Law, components, independent
from pnp_median_frame import dimacs
from pnp_residue_observations import observations


def parity(v):
    return bin(v).count("1") % 2


def particular(equations):
    pivots = {}
    for row, rhs in equations:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row, rhs
                break
            col, bit = pivots[i]
            row ^= col
            rhs ^= bit
        if not row and rhs:
            raise ArithmeticError("inconsistent translation lift")
    answer = 0
    for i,(row,rhs) in sorted(pivots.items()):
        answer |= (rhs ^ parity(row & answer)) << i
    return answer


def lift_word(word, steps):
    for step in reversed(steps):
        if step[0] == "affine":
            packed = (word << 1) | 1
            word = sum(parity(f & packed) << i for i,f in enumerate(step[1]))
        else:
            _, axes, basis, shifts, polys = step
            origin = apply(axes,word)
            t = particular((row,quadratic.evaluate(p,origin)) for row,p in zip(shifts,polys))
            word = origin ^ (t if basis is None else apply(basis,t))
    return word


def image(law, part, read):
    columns = [read(law.value(v)) for v in part.inputs]
    columns.extend(read(law.polar(v,w)) for i,v in enumerate(part.inputs) for w in part.inputs[:i])
    return independent(columns)


def trellis(law, parts, read, target, cap):
    # Keep only partial sums for which the remaining linear span still contains the deficit.
    suffix = [None] * (1+len(parts))
    suffix[-1] = {}
    for i in reversed(range(len(parts))):
        bank = suffix[i+1].copy()
        for c in image(law,parts[i],read):
            quadratic.insert(c,bank)
        suffix[i] = bank

    def inside(residual, bank):
        while residual:
            row = bank.get(residual.bit_length()-1)
            if row is None:
                return False
            residual ^= row
        return True

    if not inside(target,suffix[0]):
        return 0,None
    table = {0:(1,0)}
    for i,part in enumerate(parts):
        width = len(part.inputs)
        if 1 << width > cap:
            return None,None
        choices = {}
        for local in range(1 << width):
            word = apply(part.inputs,local)
            delta = read(law.value(word))
            if delta in choices:
                m, first = choices[delta]
                choices[delta] = m+1, first
            else:
                choices[delta] = 1,word
        new = {}
        for prev,(old_count,prefix) in table.items():
            for delta,(multiplicity,word) in choices.items():
                total = prev ^ delta
                if total in new:
                    m,first = new[total]
                    new[total] = m + old_count*multiplicity, first
                elif inside(target ^ total,suffix[i+1]):
                    new[total] = old_count*multiplicity, prefix ^ word
                    if len(new) > cap:
                        return None,None
        table = new
        if not table:
            return 0,None
    return table.get(target,(0,None))


def field_section(law, parts, read, target, cap):
    """Choose regular diagonals in successive Schur complements, then solve one linear system."""
    if any(1 << p.degree > cap for p in parts):
        return None
    ys = tuple(v for p in parts for v in p.right)
    columns = [read(law.value(v)) for v in ys]
    x = 0
    offset = 0
    for part in parts:
        k = part.degree
        mask = (1 << k)-1
        for t in range(1 << k):
            local = apply(part.left,t)
            trial = tuple(col ^ (read(law.polar(local,y)) >> offset)
                          for col,y in zip(columns[:k],part.right))
            inv = inverse(tuple(col & mask for col in trial))
            if inv is not None:
                x ^= local
                columns = [(v ^ apply(trial,apply(inv,v & mask))) >> k for v in columns[k:]]
                break
        else:
            raise ArithmeticError("no regular diagonal in a verified field component")
        offset += k
    mat = tuple(read(law.value(y) ^ law.polar(x,y)) for y in ys)
    inv = inverse(mat)
    if inv is None:
        raise ArithmeticError("singular field section after elimination")
    word = x ^ apply(ys,apply(inv,target ^ read(law.value(x))))
    if read(law.value(word)) != target:
        raise ArithmeticError("field section does not meet the original target")
    return word


def dual_layer(law, parts, cap):
    """Read the residue equations and solve the whole square-zero layer by one linear system per word."""
    coordinates = Span()
    bases = []
    radical = []
    for part in parts:
        out = independent((*part.radical_outputs,*part.outputs))
        for v in out:
            coordinates.add(v)
        bases.append(independent((*part.radical_inputs,*part.inputs))[2:])
        radical.extend(part.radical_inputs)
    def residue(value):
        word = coordinates.coords(value)
        return sum(((word >> (2*i+1)) & 1) << i for i in range(len(parts)))
    if any(residue(law.value(v)) for v in radical):
        return None,None
    target = residue(law.offset)
    local = []
    transfers = []
    for i,basis in enumerate(bases):
        entries = []
        for b in range(4):
            word = apply(basis,b)
            result = residue(law.value(word))
            outside = result & ~(1 << i)
            entries.append((word,(result >> i) & 1,outside))
            if b in (1,2):
                transfers.append(outside)
        local.append(entries)
    channels = independent(transfers)
    if 1 << len(channels) > cap:
        return None,None
    total = 0
    model = None
    charged = 0
    for i in range(1 << len(channels)):
        sigma = apply(channels,i)
        need = target ^ sigma
        choices = [[(v,off) for v,b,off in entries if b == ((need >> j) & 1)]
                   for j,entries in enumerate(local)]
        trials = 1
        for opts in choices:
            trials *= len(opts)
        charged += trials
        if charged > cap:
            return None,None
        for choice in product(*choices):
            base,signal = 0,0
            for v,off in choice:
                base ^= v
                signal ^= off
            if signal != sigma:
                continue
            span = Span()
            used = []
            for v in radical:
                if span.add(law.value(v) ^ law.polar(base,v)):
                    used.append(v)
            missing,code = span.reduce(law.offset ^ law.value(base))
            if not missing:
                total += 1 << (len(radical)-len(used))
                if model is None:
                    model = base ^ apply(used,code)
    return total,model


@dataclass(frozen=True)
class AlgebraResult:
    answer: Optional[bool]
    count: Optional[int]
    method: str
    pieces: tuple
    witness: object = None


def analyse(law, cap, with_witness=False, root_only=False):
    parts = components(law)
    scope = tuple((p.kind,p.degree) for p in parts)
    span = Span()
    masks = []
    for part in parts:
        start = len(span.pivots)
        for v in part.outputs:
            if not span.add(v):
                raise ArithmeticError("overlapping centroid outputs")
        masks.append(((1 << len(part.outputs))-1) << start)
    read = span.coords
    target = read(law.offset)

    dual = all(p.kind == "dual" for p in parts)
    def observed():
        answer,word,method = observations(law,parts,cap)
        if answer is None:
            return None
        return AlgebraResult(answer,None if answer else 0,"residue observations: "+method,
                             scope,word if with_witness else None)
    if dual and root_only:
        result = observed()
        if result is not None:
            return result
    if dual:
        known,word = dual_layer(law,parts,cap)
        if known is not None:
            return AlgebraResult(bool(known),known,"square-zero layer",scope,word if with_witness else None)
    known, word = trellis(law,parts,read,target,cap)
    if known is not None:
        return AlgebraResult(bool(known),known,"component sums",scope,word if with_witness else None)
    if dual and not root_only:
        result = observed()
        if result is not None:
            return result

    # A field component can be filled for every target. Remove the largest
    # family of such components whose inputs cannot change an outside equation.
    support = []
    for part in parts:
        used = 0
        for v in image(law,part,read):
            used |= v
        support.append(used)
    keep = {i for i,p in enumerate(parts) if p.kind != "field"}
    while True:
        mask = sum(masks[i] for i in keep)
        more = {i for i,v in enumerate(support) if v & mask}
        if more <= keep:
            break
        keep |= more
    if len(keep) == len(parts):
        return AlgebraResult(None,None,"unresolved",scope)
    core = [p for i,p in enumerate(parts) if i in keep]
    fields = [p for i,p in enumerate(parts) if i not in keep]
    size, fixed = trellis(law,core,lambda v:read(v) & mask,target & mask,cap)
    if size is None:
        return AlgebraResult(None,None,"unresolved",scope)
    if not size:
        return AlgebraResult(False,0,"field extension of an empty core",scope)
    model = None
    if with_witness:
        positions = tuple(indices(((1 << law.r)-1) ^ mask))
        def projection(v):
            z = read(v)
            return sum(((z >> k) & 1) << j for j,k in enumerate(positions))
        rest = field_section(law,fields,projection,projection(law.offset ^ law.value(fixed)),cap)
        if rest is not None:
            model = fixed ^ rest
            if law.value(model) != law.offset:
                raise ArithmeticError("wrong original quadratic root")
    kind = "odd field fibre" if not core else "field extension of a nonempty core"
    return AlgebraResult(True,None,kind,scope,model)


def solve(raw, cap=None, with_witness=False, fallback=True, root_only=False):
    raw = [tuple(row) for row in raw]
    if cap is None:
        cap = max(64,4*(1+len(raw)+sum(map(len,raw))))
    if cap < 1:
        raise ValueError("state budget must be positive")
    n, polys = quadratic.compile_source(raw)
    steps = [] if with_witness else None
    n, polys, free = quadratic.reduce_system(n,polys,steps)
    if n:
        result = analyse(Law(n,polys),cap,with_witness,root_only)
    else:
        ok = not any(0 in p for p in polys)
        result = AlgebraResult(ok,int(ok),"affine",(),0 if ok and with_witness else None)
    if result.answer is None and fallback:
        other = quadratic.solve(raw)
        return AlgebraResult(other.answer,other.count,other.method,result.pieces)
    witness = None
    if result.witness is not None:
        word = lift_word(result.witness,steps)
        names = sorted({abs(v) for row in raw for v in row})
        witness = tuple(v if word >> i & 1 else -v for i,v in enumerate(names))
        pos = set(witness)
        if not all(any(v in pos for v in row) for row in raw):
            raise ArithmeticError("lifted word fails an original clause")
    count = None if result.count is None else result.count << free
    return AlgebraResult(result.answer,count,result.method,result.pieces,witness)


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("--witness",action="store_true",help="also lift an available root to original signed names")
    parser.add_argument("--decision",action="store_true",help="try residue observations before exact counting")
    args = parser.parse_args()
    out = solve(dimacs(args.source),with_witness=args.witness,root_only=args.decision)
    print({True:"SAT",False:"UNSAT",None:"UNRESOLVED"}[out.answer])
    if out.count is not None:
        print(f"models on occurring variables: {out.count}")
    print(out.method,dict(Counter(out.pieces)))
    if out.witness is not None:
        print("v",*out.witness,0)


if __name__ == "__main__":
    main()
