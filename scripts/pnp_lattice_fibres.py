"""Decide a raw 3-CNF via its rational affine equations and the integer points of their unit box."""
import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys

from pnp_box_lp import feasible
from pnp_box_lattice import coordinate_images
from pnp_median_frame import dimacs, two_sat


def affine_chart(n, equations):
    """Express each physical coordinate as offset + a rational linear form in free physical coordinates."""
    pivots = {}
    for coefficients, rhs in equations:
        row = {i:Fraction(v) for i,v in coefficients.items() if v}
        rhs = Fraction(rhs)
        while row:
            i = min(row)
            scale = row.pop(i)
            if i not in pivots:
                pivots[i] = rhs/scale,{j:v/scale for j,v in row.items()}
                break
            c,tail = pivots[i]
            rhs -= scale*c
            for j,v in tail.items():
                u = row.get(j,0)-scale*v
                if u:
                    row[j] = u
                else:
                    row.pop(j,None)
        else:
            if rhs:
                return None
    axes = [i for i in range(n) if i not in pivots]
    forms = [None]*n
    for j,i in enumerate(axes):
        forms[i] = 0,{j:1}
    for i in sorted(pivots,reverse=True):
        origin,tail = pivots[i]
        coeff = defaultdict(int)
        for j,v in tail.items():
            c,line = forms[j]
            origin -= v*c
            for k,u in line.items():
                coeff[k] -= v*u
        forms[i] = origin,{k:v for k,v in coeff.items() if v}
    return axes,forms


def integral_form(origin, coeff):
    den = origin.denominator
    for v in coeff.values():
        den = lcm(den,v.denominator)
    return int(den*origin),{j:int(den*v) for j,v in coeff.items()},den


def local_equations(arity, allowed):
    base = allowed[0]
    rows = [({j:((w>>j)&1)-((base>>j)&1) for j in range(arity)},0) for w in allowed[1:]]
    axes,normal = affine_chart(arity,rows)
    for k in range(len(axes)):
        _,a,_ = integral_form(0,{j:line[k] for j,(_,line) in enumerate(normal) if k in line})
        yield a,sum(v for j,v in a.items() if base>>j&1)


def raw_system(raw):
    """Use the affine hull of each actual support. Give residual clauses unique binary slack bits."""
    names = sorted({abs(v) for row in raw for v in row})
    index = {v:i for i,v in enumerate(names)}
    groups = defaultdict(set)
    for literals in raw:
        if len(literals)>3 or 0 in literals:
            raise ValueError("expected width at most three and nonzero literals")
        if any(-v in literals for v in literals):
            continue
        row = frozenset(literals)
        groups[tuple(sorted(abs(v) for v in row))].add(row)
    n = len(names)
    equations, covered = [],set()
    for support in sorted(groups,key=lambda a:(len(a),a)):
        arity = len(support)
        local = set().union(*(groups.get(key,()) for k in range(arity+1) for key in combinations(support,k)))
        positions = {v:j for j,v in enumerate(support)}
        allowed = [w for w in range(1<<arity) if all(any(bool((w>>positions[abs(v)])&1)==(v>0) for v in clause) for clause in local)]
        if not allowed:
            return names,n,[({},1)]
        hull = list(local_equations(arity,allowed))
        equations.extend(({index[support[j]]:v for j,v in a.items()},b) for a,b in hull)
        bits = [w for w in range(1<<arity) if all(sum(v for j,v in a.items() if w>>j&1)==b for a,b in hull)]
        if len(bits)==len(allowed):
            covered.update(local)
    for clauses in groups.values():
        for clause in sorted(clauses-covered,key=lambda v:tuple(sorted(v))):
            a = {index[abs(v)]:(1 if v>0 else -1) for v in clause}
            for j in range((len(clause)-1).bit_length()):
                a[n] = -(1<<j)
                n += 1
            equations.append((a,1-sum(v<0 for v in clause)))
    return names,n,equations


def signed_system(sites):
    lookup = {}
    rows = []
    for site in sites:
        if len(site)!=3:
            raise ValueError("expected three signed observations")
        a = defaultdict(int)
        b = 1
        for name,neg in site:
            if neg not in (0,1):
                raise ValueError("invalid observation sign")
            b -= neg
            if name is not None:
                i = lookup.setdefault(name,len(lookup))
                a[i] += 1-2*neg
        rows.append((dict(a),b))
    return lookup,rows


@dataclass(frozen=True)
class Result:
    answer: object
    word: object
    method: str


def projection_rows(forms, width):
    """Learn the rational hull of the surviving Boolean words on small coordinate projections."""
    groups = defaultdict(list)
    for i,(offset,line) in enumerate(forms):
        if line:
            leading = line[min(line)]
            direction = tuple(sorted((j,Fraction(v,leading)) for j,v in line.items()))
            groups[direction].append((i,offset,leading))
    learned = []
    for group in groups.values():
        if len(group)<2:
            continue
        i,h,a = group[0]
        keep = [t for t in (0,1) if all(c+b*Fraction(t-h,a) in (0,1) for _,c,b in group)]
        if not keep:
            return [({},1)]
        if len(keep)==1:
            learned.append(({i:1},keep[0]))
    if learned or width==2:
        return learned
    active = [i for i,(_,line) in enumerate(forms) if line]
    for k in range(3,min(width,len(active))+1):
        for subset in combinations(active,k):
            basis = sorted(set().union(*(forms[i][1] for i in subset)))
            _,normal = affine_chart(k,[({j:forms[i][1].get(v,0) for j,i in enumerate(subset)},0) for v in basis])
            free = {j for _,line in normal for j in line}
            if not free:
                continue
            constraints = []
            for v in free:
                coeff = [line.get(v,0) for _,line in normal]
                constraints.append((coeff,sum(a*forms[i][0] for a,i in zip(coeff,subset))))
            words = [w for w in range(1<<k) if all(sum(a for j,a in enumerate(row) if w>>j&1)==b for row,b in constraints)]
            if not words:
                return [({},1)]
            hull = list(local_equations(k,words))
            if len(hull)>len(constraints):
                return [({subset[j]:c for j,c in row.items()},b) for row,b in hull]
    return []


def integer_box(n, equations, cap=64, deletions=0, pivot_cap=None, projection_width=2):
    if cap<1 or deletions<0 or projection_width<2:
        raise ValueError("invalid budget")
    equations = list(equations)

    def face(pins):
        rows = equations+[({i:1},v) for i,v in pins]
        while True:
            chart = affine_chart(n,rows)
            if chart is None:
                return Result(False,None,"inconsistent rational rows")
            axes,raw_forms = chart
            forms = [integral_form(h,c) for h,c in raw_forms]
            d = len(axes)
            images = coordinate_images(d,forms)
            if images is None:
                return Result(False,None,"empty affine integer lattice")
            fixed = []
            clauses = []
            dense = False
            for i,(h,c,q) in enumerate(forms):
                if not c:
                    if h not in (0,q):
                        return Result(False,None,"fixed non-Boolean coordinate")
                    continue
                lo = h+sum(min(0,v) for v in c.values())
                hi = h+sum(max(0,v) for v in c.values())
                origin,period = images[i]
                ends = [t for t in (0,1) if lo<=t*q<=hi and
                        ((t-origin)%period==0 if period else t==origin)]
                if len(c)<=2:
                    possible = set()
                    ids = tuple(c)
                    for sel in product((0,1),repeat=len(ids)):
                        k = h+sum(b*c[j] for b,j in zip(sel,ids))
                        if k not in (0,q):
                            clauses.append(tuple(-j-1 if b else j+1 for b,j in zip(sel,ids)))
                        else:
                            possible.add(k//q)
                    ends = [t for t in ends if t in possible]
                else:
                    dense = True
                if not ends:
                    return Result(False,None,"integer interval obstruction")
                if len(ends)==1:
                    fixed.append(({i:1},ends[0]))
            if not fixed:
                fixed = projection_rows(raw_forms,projection_width)
            if not fixed:
                break
            rows.extend(fixed)

        def lift(point):
            values = []
            for h,c,q in forms:
                v = h+sum(a*point[j] for j,a in c.items())
                if v not in (0,q):
                    return None
                values.append(int(v==q))
            return tuple(values)
        def checked(point,tag):
            word = lift(point)
            return None if word is None else Result(True,word,tag)

        shadow = two_sat(clauses)
        if shadow is None:
            return Result(False,None,"binary coordinate obstruction")
        candidate = checked([shadow.get(j+1,0) for j in range(d)],"binary coordinate model")
        if candidate is not None:
            return candidate
        if not dense:
            raise ArithmeticError("binary affine chart failed to lift")
        if (1<<d)<=cap:
            for point in product((0,1),repeat=d):
                candidate = checked(point,"rational affine basis")
                if candidate is not None:
                    return candidate
            return Result(False,None,"rational affine basis")

        inequalities = []
        for h,c,q in forms:
            if c:
                line = tuple(c.get(i,0) for i in range(d))
                inequalities.extend(((line,q-h),(tuple(-v for v in line),h)))
        ok,point = feasible(d,inequalities,pivot_cap)
        if not ok:
            return Result(False,None,"empty rational box")
        if point is not None:
            candidate = checked(point,"integral rational vertex")
            if candidate is not None:
                return candidate
            return Result(None,None,"fractional rational vertex")
        # An integral box-polytope retains an integral vertex on each nonempty exposed coordinate face.
        pins_rows = []
        point = []
        for j in range(d):
            unit = tuple(int(i==j) for i in range(d))
            zero = (unit,0)
            one = (tuple(-v for v in unit),-1)
            possible,_ = feasible(d,inequalities+pins_rows+[zero],pivot_cap)
            if not possible and not feasible(d,inequalities+pins_rows+[one],pivot_cap)[0]:
                return Result(None,None,"fractional rational face")
            point.append(int(not possible))
            pins_rows.append(zero if possible else one)
        candidate = checked(point,"integral exposed faces")
        return candidate or Result(None,None,"fractional rational face")

    first = face([])
    if first.answer is not None:
        return first
    for size in range(1,min(n,deletions)+1):
        for subset in combinations(range(n),size):
            ruled_out = True
            for values in product((0,1),repeat=size):
                res = face(list(zip(subset,values)))
                if res.answer:
                    return Result(True,res.word,"coordinate deletion: "+res.method)
                if res.answer is None:
                    ruled_out = False
            if ruled_out:
                return Result(False,None,"all coordinate faces excluded")
    return first


def combined_box(n,rows,physical,inputs,cap,deletions=0,pivot_cap=None,projection_width=2,
                 prime_count=8,filter_modulus=1):
    from pnp_choice_projection import project,decide_projection
    from pnp_syndrome_quotient import solve_box
    if cap<1 or deletions<0 or projection_width<2 or prime_count<0 or filter_modulus<1:
        raise ValueError("invalid solver budget")
    projected = project(physical,inputs)
    answer,word,tag = decide_projection(projected,inputs,cap,quick=True)
    if answer is not None:
        return Result(answer,word,tag)
    geometry = integer_box(n,rows,cap,deletions,pivot_cap,projection_width)
    if geometry.answer is not None:
        return geometry
    answer,word,tag = decide_projection(projected,inputs,cap)
    if answer is not None:
        return Result(answer,word,tag)
    answer,word,m = solve_box(n,rows,prime_count,filter_modulus)
    if answer is not None:
        return Result(answer,word,f"finite syndrome group of order {m}")
    return geometry


def solve_sites(sites, cap):
    from pnp_choice_projection import signed_inputs
    from pnp_roof_cuts import solve_box
    sites = list(sites)
    lookup,rows = signed_system(sites)
    names,inputs = signed_inputs(sites)
    if list(lookup)!=names:
        raise ArithmeticError("inconsistent signed coordinate indexing")
    result = combined_box(len(names),rows,len(names),inputs,cap)
    if result.answer is None:
        cut = solve_box(len(names),rows)
        if cut.answer is not None:
            result = Result(cut.answer,cut.word,"complementary cuts of the affine integer chart")
    if result.answer is not True:
        return result.answer,None,result.method
    colors = []
    for site in sites:
        selected = [j for j,(k,neg) in enumerate(site) if (result.word[lookup[k]] if k is not None else 0)^neg]
        if len(selected)!=1:
            raise ArithmeticError("integer box root fails a signed site")
        colors.append(selected[0])
    return True,colors,result.method


def solve(raw, cap=None, deletions=0, pivot_cap=None, projection_width=2, prime_count=8, filter_modulus=1):
    from pnp_choice_projection import cnf_inputs
    from pnp_roof_cuts import solve_raw,solve_box,solve_separated
    from pnp_matching_boundary import solve_raw as solve_boundary
    from pnp_spin_minimum import paired_source
    from pnp_interval_field import decode_source
    raw = [tuple(row) for row in raw]
    if cap is None or cap > 0:
        answer, word, details = solve_boundary(raw, cap)
        if answer is not None and details is not None:
            return Result(answer, word, "signed matching-edge boundary of the original clauses")
        budget = cap if cap is not None else max(64, 4*(1+len(raw)+sum(map(len,raw))))
        answer, word, field = decode_source(raw, budget)
        if answer is not None:
            return Result(answer, word, "Dirichlet intervals of the original clauses: "+field.method)
        answer,word,proofs=paired_source(raw,dense_only=True)
        if answer is not None and proofs:
            return Result(answer,word,"integer spin minimum of complementary source clauses")
    names,n,rows = raw_system(raw)
    source,inputs = cnf_inputs(raw)
    if source!=names:
        raise ArithmeticError("inconsistent source coordinate indexing")
    if cap is None:
        cap = max(64,4*(1+len(raw)+sum(map(len,raw))))
    out = combined_box(n,rows,len(names),inputs,cap,deletions,pivot_cap,projection_width,prime_count,filter_modulus)
    if out.answer is None:
        cut = solve_raw(raw)
        if cut.answer is not None:
            return Result(cut.answer,cut.word,"complementary cuts of the original clauses")
        cut = solve_separated(raw,max(64,4*(1+len(raw)+len(names))))
        if cut.answer is not None:
            return Result(cut.answer,cut.word,"component cuts after a source pin")
        cut = solve_box(n,rows)
        if cut.answer is not None:
            out = Result(cut.answer,cut.word,"complementary cuts of the affine integer chart")
        else:
            from pnp_palette_fibres import solve as solve_palette
            palette = solve_palette(raw, compile_unrecognized=True)
            if palette.answer is not None:
                return Result(palette.answer,palette.word,palette.method)
    if out.answer is not True:
        return out
    word = tuple(v if b else -v for v,b in zip(names,out.word))
    selected = set(word)
    if not all(any(v in selected for v in row) for row in raw):
        raise ArithmeticError("integer box root fails an original clause")
    return Result(True,word,out.method)


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("--deletions",type=int,default=0,help="try all sets of at most this many physical or slack coordinates")
    parser.add_argument("--projection-width",type=int,default=2,help="maximum arity for rational affine projection closure")
    parser.add_argument("--witness",action="store_true")
    parser.add_argument("--quotient-primes",type=int,default=8,help="number of consecutive primes for the final syndrome test")
    parser.add_argument("--filter-modulus",type=int,default=1,help="initial cyclic group order for the final syndrome test")
    parser.add_argument("--certificate",type=Path,help="save an original word or a supported mod-three contradiction when available")
    args = parser.parse_args()
    if args.certificate is not None and args.certificate.resolve()==args.source.resolve():
        parser.error("source and certificate must differ")
    raw = dimacs(args.source)
    result = solve(raw,deletions=args.deletions,projection_width=args.projection_width,
                   prime_count=args.quotient_primes,filter_modulus=args.filter_modulus)
    print({True:"SAT",False:"UNSAT",None:"UNRESOLVED"}[result.answer])
    print(result.method)
    if args.witness and result.word is not None:
        print("v",*result.word,0)
    if args.certificate is not None:
        from pnp_box_receipt import certificate
        receipt = certificate(raw,result.word) if result.answer is not None else None
        if receipt is not None:
            args.certificate.write_text(json.dumps(receipt,separators=(",",":"))+"\n",encoding="utf8")
            print("saved certificate",args.certificate)
        else:
            print("no word or mod-three certificate available")


if __name__=="__main__":
    main()
