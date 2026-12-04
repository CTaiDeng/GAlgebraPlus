"""Project private exact-one choices onto signed clauses on the original exterior coordinates."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from pnp_median_frame import two_sat
from pnp_quadratic_fibres import linear_solution


def _ban(keys, word):
    return tuple(-v if word >> j & 1 else v for j,v in enumerate(keys))


def _unique(literals):
    values = set(literals)
    if any(-v in values for v in values):
        return None
    return tuple(sorted(values, key=abs))


def _one(keys, allowed):
    if len(keys) != 3 or len(allowed) != 3:
        return None
    for mask in range(8):
        if all((w ^ mask).bit_count() == 1 for w in allowed):
            return _ban(keys, mask)
    return None


def source_tables(raw):
    names = sorted({abs(v) for row in raw for v in row})
    index = {name:i+1 for i,name in enumerate(names)}
    groups = defaultdict(set)
    for row in raw:
        if len(row)>3 or 0 in row:
            raise ValueError("expected nonzero signed literals of width at most three")
        clause = _unique((index[abs(v)] if v>0 else -index[abs(v)]) for v in row)
        if clause is not None:
            groups[tuple(map(abs,clause))].add(clause)
    sites, covered = [], set()
    for keys in groups:
        if len(keys)!=3:
            continue
        local = set().union(*(groups.get(s,()) for k in range(4) for s in combinations(keys,k)))
        allowed = {w for w in range(8) if not any(set(c)<=set(_ban(keys,w)) for c in local)}
        site = _one(keys,allowed)
        if site:
            sites.append(site)
            covered.update(local)
    clauses = [c for rows in groups.values() for c in sorted(rows-covered)]
    return names,sites,clauses


def _table(literals, exact, aliases):
    renamed = []
    for name,neg in literals:
        key,flip = aliases[name]
        renamed.append((key,neg ^ flip))
    keys = tuple(sorted({v for v,_ in renamed if v}))
    positions = {v:j for j,v in enumerate(keys)}
    allowed = set()
    for word in range(1 << len(keys)):
        hits = sum(((word>>positions[v] & 1) if v else 0) ^ s for v,s in renamed)
        if (hits==1 if exact else hits>0):
            allowed.add(word)
    return keys,allowed


def affine_names(n, inputs):
    """Keep original relations and only substitute coordinate constants or signed equalities implied by them."""
    equations = []
    while True:
        solution = linear_solution(n,equations)
        if solution is None:
            return None
        forms,_ = solution
        first = {}
        aliases = [(0,0)]
        for i,value in enumerate(forms,1):
            direction,flip = divmod(value,2)
            if direction:
                key,phase = first.setdefault(direction,(i,flip))
                aliases.append((key,phase^flip))
            else:
                aliases.append((0,flip))
        tables = {}
        for literals,exact in inputs:
            keys,allowed = _table(literals,exact,aliases)
            if keys in tables:
                tables[keys].intersection_update(allowed)
            else:
                tables[keys] = allowed
            if not tables[keys]:
                return None
        added = []
        for keys,allowed in tables.items():
            for mask in range(1,1<<len(keys)):
                values = {(w&mask).bit_count() & 1 for w in allowed}
                if len(values)!=1:
                    continue
                rhs = next(iter(values))
                left,value = 0,0
                for j,k in enumerate(keys):
                    if mask>>j&1:
                        left |= 1 << (k-1)
                        value ^= forms[k-1]
                if value != rhs:
                    added.append((left,rhs))
        if not added:
            return aliases,tables
        equations.extend(added)


def signed_inputs(sites):
    names = list(dict.fromkeys(v for row in sites for v,_ in row if v is not None))
    index = {v:i+1 for i,v in enumerate(names)}
    constraints = []
    for row in sites:
        if len(row)!=3 or any(s not in (0,1) for _,s in row):
            raise ValueError("expected three signed observations")
        constraints.append(([(index[v] if v is not None else 0,s) for v,s in row],True))
    return names,constraints


def cnf_inputs(raw):
    names,sites,clauses = source_tables(raw)
    def signed(row):
        return [(abs(v),int(v<0)) for v in row]
    return names,[(signed(row),True) for row in sites]+[(signed(row),False) for row in clauses]


@dataclass
class Projection:
    aliases: list
    leaves: list
    choices: list
    clauses: list

    def lift(self, exterior):
        values = dict(exterior)
        def hit(lit):
            return values.get(abs(lit),0) == (lit>0)
        def set_hit(lit,yes):
            values[abs(lit)] = int(yes if lit>0 else not yes)
        for site,cases in self.choices:
            chosen = next((j for j,term in cases if all(hit(v) for v in term)),None)
            if chosen is None:
                raise ArithmeticError("exterior word has no local extension")
            for j,v in enumerate(site):
                set_hit(v,j==chosen)
        for private,left,right in self.leaves:
            count = int(hit(left))+int(hit(right))
            if count>1:
                raise ArithmeticError("two true literals in a projected private row")
            set_hit(private,count==0)
        return tuple(values.get(v,0)^s for v,s in self.aliases[1:])


def project(n, inputs):
    simplified = affine_names(n,inputs)
    if simplified is None:
        return None
    aliases,tables = simplified
    sites,clauses = [],set()
    for keys,allowed in tables.items():
        site = _one(keys,allowed)
        if site:
            sites.append(site)
        else:
            clauses.update(_ban(keys,w) for w in range(1<<len(keys)) if w not in allowed)
    uses = Counter(abs(v) for row in [*sites,*clauses] for v in row)
    leaves,core = [],[]
    for site in sites:
        j = next((j for j,v in enumerate(site) if uses[abs(v)]==1),None)
        if j is None:
            core.append(site)
        else:
            left,right = site[(j+1)%3],site[(j+2)%3]
            leaves.append((site[j],left,right))
            clauses.add(_unique((-left,-right)))
    degrees = Counter(abs(v) for site in core for v in site)
    owner = {abs(v):i for i,site in enumerate(core) if all(degrees[abs(l)]==1 for l in site) for v in site}
    active = set(owner.values())
    for clause in clauses:
        touched = {owner[abs(v)] for v in clause if abs(v) in owner}
        if len(touched)>1 or sum(abs(v) not in owner for v in clause)>1:
            active.difference_update(touched)
    owner = {v:i for v,i in owner.items() if i in active}
    incident = defaultdict(list)
    output = set()
    for clause in clauses:
        which = next((owner[abs(v)] for v in clause if abs(v) in owner),None)
        if which is None:
            output.add(clause)
        else:
            incident[which].append(clause)
    choices = []
    for i,site in enumerate(core):
        if i not in active:
            output.add(_unique(site))
            output.update(_unique((-a,-b)) for a,b in combinations(site,2))
            continue
        cases = []
        for j,v in enumerate(site):
            true_lits = {a if a==v else -a for a in site}
            needed = []
            for clause in incident[i]:
                if any(a in true_lits for a in clause):
                    continue
                other = [a for a in clause if abs(a) not in owner]
                if not other:
                    break
                needed.append(other[0])
            else:
                term = _unique(needed)
                if term is not None:
                    cases.append((j,term))
        # Distribute the disjunction of at most three conjunctions, one clause per selection.
        for picked in product(*(term for _,term in cases)):
            clause = _unique(picked)
            if clause is not None:
                output.add(clause)
        choices.append((site,cases))
    return Projection(aliases,leaves,choices,sorted(output,key=lambda c:(len(c),c)))


def horn_model(clauses):
    """Return applicability, and a lifted model or None for a Horn contradiction."""
    orientation = two_sat([(-a,-b) for row in clauses for a,b in combinations(row,2)])
    if orientation is None:
        return False,None
    # In the chosen coordinates the signs true at the orientation become positive.
    rows = [tuple(v if orientation.get(abs(v),0) else -v for v in row) for row in clauses]
    ones = set()
    while True:
        old = len(ones)
        for row in rows:
            if any(v<0 and -v not in ones for v in row):
                continue
            head = next((v for v in row if v>0),None)
            if head is None:
                return True,None
            ones.add(head)
        if len(ones)==old:
            break
    keys = {abs(v) for row in clauses for v in row}
    return True,{v:int((v in ones)==bool(orientation.get(v,0))) for v in keys}


def affine_model(clauses):
    """Recover all parity equations of each exterior support, then check the same exterior word."""
    keys = sorted({abs(v) for row in clauses for v in row})
    ids = {v:i for i,v in enumerate(keys)}
    groups = defaultdict(set)
    for row in clauses:
        labels = tuple(sorted(abs(v) for v in row))
        groups[labels].add(sum(1<<j for j,v in enumerate(labels) if -v in row))
    equations = []
    for labels,forbidden in groups.items():
        arity = len(labels)
        allowed = set(range(1<<arity))-forbidden
        if not allowed:
            return True,None
        for mask in range(1,1<<arity):
            outcomes = {(w&mask).bit_count()&1 for w in allowed}
            if len(outcomes)==1:
                left = sum(1<<ids[v] for j,v in enumerate(labels) if mask>>j&1)
                equations.append((left,next(iter(outcomes))))
    found = linear_solution(len(keys),equations)
    if found is None:
        return True,None
    forms,_ = found
    word = {v:f&1 for v,f in zip(keys,forms)}
    if all(any(bool(word[abs(v)])==(v>0) for v in row) for row in clauses):
        return True,word
    return False,None


def decide_projection(projection,inputs,cap,quick=False):
    if projection is None:
        return False,None,"affine contradiction on the signed sites"
    formula = projection.clauses
    removed = any(key!=i for i,(key,s) in enumerate(projection.aliases))
    private = bool(projection.leaves or projection.choices)
    if not (removed or private) and formula:
        return None,None,"no private choice projected"
    ok,word = horn_model(formula)
    method = "renamable Horn"
    if not ok:
        ok,word = affine_model(formula)
        method = "exterior affine equations"
    if not ok:
        if quick:
            return None,None,"exterior clauses unresolved"
        from pnp_lattice_fibres import integer_box,raw_system
        keys,width,rows = raw_system(formula)
        result = integer_box(width,rows,cap)
        if result.answer is None:
            from pnp_roof_cuts import solve_raw,solve_separated
            cut = solve_raw(formula)
            if cut.answer is None:
                cut = solve_separated(formula,max(64,4*(1+len(formula)+len(keys))))
                if cut.answer is None:
                    return None,None,"exterior clauses unresolved"
            word = None if cut.word is None else {abs(v):int(v>0) for v in cut.word}
            method = "exterior complementary cuts"
        else:
            word = None if not result.answer else dict(zip(keys,result.word))
            method = "exterior integer box"
    tag = ("private choices: " if private else "affine coordinate identifications: ")+method
    if word is None:
        return False,None,tag
    if not all(any(bool(word.get(abs(v),0))==(v>0) for v in row) for row in formula):
        raise ArithmeticError("exterior solver returned an invalid word")
    full = projection.lift(word)
    for row,exact in inputs:
        hits = sum(((full[v-1] if v else 0)^s) for v,s in row)
        if not (hits==1 if exact else hits>0):
            raise ArithmeticError("projected word fails original constraint")
    return True,full,tag


def decide(n,inputs,cap):
    return decide_projection(project(n,inputs),inputs,cap)


def main():
    import argparse
    import json
    import sys
    from pathlib import Path
    from pnp_median_frame import dimacs
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("--certificate",type=Path)
    parser.add_argument("--witness",action="store_true")
    args = parser.parse_args()
    if args.certificate is not None and args.certificate.resolve()==args.source.resolve():
        parser.error("source and certificate must differ")
    raw = dimacs(args.source)
    names,inputs = cnf_inputs(raw)
    answer,word,tag = decide(len(names),inputs,max(64,4*(1+len(raw)+sum(map(len,raw)))))
    print({True:"SAT",False:"UNSAT",None:"UNRESOLVED"}[answer])
    print(tag)
    original = None if word is None else [v if b else -v for v,b in zip(names,word)]
    if args.witness and original is not None:
        print("v",*original,0)
    if args.certificate is not None:
        from pnp_choice_proof import certificate
        receipt = None if answer is None else certificate(raw,original)
        if receipt is not None:
            args.certificate.write_text(json.dumps(receipt,separators=(",",":"))+"\n",encoding="utf8")
            print("saved certificate",args.certificate)
        else:
            print("no original-clause certificate within budget")


if __name__=="__main__":
    main()
