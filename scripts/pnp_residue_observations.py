"""Read binary observations on three-point residue fibres and solve affordable parity conditions."""
from itertools import combinations
from pnp_field_pencil import Span, apply, indices
from pnp_median_frame import two_sat
from pnp_polar_algebra import independent
from pnp_quadratic_fibres import linear_solution
from pnp_observation_matching import exact_one
from pnp_lattice_fibres import solve_sites


def odd(word):
    return bin(word).count("1") % 2


def word_of(assignment):
    return sum(1 << (v-1) for v,b in assignment.items() if b)


def closure_search(n, clauses, rows, start, cap):
    # Flip coordinates relative to a model, making the binary formula Horn.
    if all(not odd(start & row) for row in rows):
        return True,start
    links = [set() for _ in range(n)]
    clashes = [0] * n
    blocked = 0
    for clause in clauses:
        c = [(-l if start >> (abs(l)-1) & 1 else l) for l in clause]
        if len(c)==1:
            blocked |= 1 << (-c[0]-1)
        elif max(c)<0:
            a,b = -c[0]-1,-c[1]-1
            clashes[a] |= 1 << b
            clashes[b] |= 1 << a
        else:
            links[-min(c)-1].add(max(c)-1)
    singles = []
    for i in range(n):
        mask = 0
        todo = [i]
        while todo:
            v = todo.pop()
            if mask >> v & 1:
                continue
            mask |= 1 << v
            todo.extend(links[v])
        if mask & blocked or any(mask & clashes[v] for v in indices(mask)):
            continue
        singles.append(mask)
    singles = tuple(dict.fromkeys(singles))
    seen, layer = {0}, [0]
    k = len(rows)
    for _ in range(k):
        next_layer = []
        for current in layer:
            for bitset in singles:
                nxt = current | bitset
                if nxt in seen or any(current & clashes[i] for i in indices(bitset)):
                    continue
                value = start ^ nxt
                if all(not odd(value & row) for row in rows):
                    return True,value
                seen.add(nxt)
                if len(seen)>cap:
                    return None,None
                next_layer.append(nxt)
        if not next_layer:
            break
        layer = next_layer
    return False,None


def pin_search(clauses, rows, cap):
    pin = 0
    remaining = rows[:]
    while any(bin(row).count("1")>2 for row in remaining):
        frequency = {}
        for row in remaining:
            if bin(row).count("1")>2:
                for i in indices(row):
                    frequency[i] = frequency.get(i,0)+1
        i = max(frequency,key=frequency.get)
        pin |= 1 << i
        if 1 << bin(pin).count("1") > cap:
            return None,None
        remaining = [row & ~pin for row in remaining]
    axes = tuple(1 << i for i in indices(pin))
    for t in range(1 << len(axes)):
        value = apply(axes,t)
        extra = [(i+1 if (value >> i)&1 else -i-1,) for i in indices(pin)]
        for row,rest in zip(rows,remaining):
            names = list(indices(rest))
            for word in range(1 << len(names)):
                if odd(word) != odd(row & value):
                    extra.append(tuple(-v-1 if word >> j & 1 else v+1 for j,v in enumerate(names)))
        answer = two_sat(clauses+extra)
        if answer is not None:
            return True,word_of(answer)
    return False,None


def binary_parities(n, clauses, equations, cap):
    """Eliminate every implied unary or binary parity before bounding the residual row rank."""
    solution = linear_solution(n,equations)
    if solution is None:
        return False,None,"inconsistent parity rows"
    forms,_ = solution
    labels = {}
    names = []
    for f in forms:
        direction = f >> 1
        if direction and direction not in labels:
            labels[direction] = 1+len(labels)
        names.append(labels.get(direction,0))
    rewritten = []
    for clause in clauses:
        row = set()
        satisfied = False
        for l in clause:
            i = abs(l)-1
            value_at_zero = (forms[i] & 1) == int(l>0)
            if names[i]==0:
                satisfied |= value_at_zero
            else:
                row.add(-names[i] if value_at_zero else names[i])
        if not satisfied and not any(-l in row for l in row):
            rewritten.append(tuple(sorted(row)))
    assignment = two_sat(rewritten)
    if assignment is None:
        return False,None,"binary contradiction"
    def restore(word):
        return sum(((f & 1) ^ (((word >> (j-1)) & 1) if j else 0)) << i
                   for i,(f,j) in enumerate(zip(forms,names)))
    start = word_of(assignment)
    masks = set()
    for row,rhs in equations:
        mask = 0
        for i in indices(row):
            rhs ^= forms[i]&1
            if names[i]:
                mask ^= 1 << (names[i]-1)
        if rhs:
            raise ArithmeticError("inconsistent affine origin")
        if mask:
            masks.add(mask)
    rows = list(independent(sorted(masks,key=lambda m:(bin(m).count("1"),m))))
    if all(not odd(row & start) for row in rows):
        return True,restore(start),"binary reference"
    answer,word = pin_search(rewritten,rows,cap)
    label = "binary pins"
    if answer is None:
        m = len(labels)
        budget = max(cap,1+m+m*(m-1)//2) if len(rows)<=2 else cap
        answer,word = closure_search(m,rewritten,rows,start,budget)
        label = "least binary models"
    return answer,None if word is None else restore(word),label


def observations(law, parts, cap):
    chart = Span()
    bases = []
    for p in parts:
        for v in independent((*p.radical_outputs,*p.outputs)):
            chart.add(v)
        bases.append(independent((*p.radical_inputs,*p.inputs))[2:])
    read = chart.coords
    target = read(law.offset)
    residue_mask = sum(2 << (2*i) for i in range(len(parts)))
    fixed = 0
    locks = []
    data = []
    for i,(p,basis) in enumerate(zip(parts,bases)):
        low,high = 1 << (2*i),2 << (2*i)
        if any(read(law.value(v)) & ~low for v in p.radical_inputs):
            return None,None,"crossed radical rows"
        allowed = []
        singular = []
        for word in range(4):
            v = apply(basis,word)
            out = read(law.value(v))
            if out & residue_mask & ~high:
                return None,None,"crossed residue rows"
            if (out ^ target) & high:
                continue
            allowed.append((v,out))
            if all(not (read(law.value(w) ^ law.polar(v,w)) & low) for w in p.radical_inputs):
                singular.append(v)
        if len(allowed)==1:
            fixed ^= allowed[0][0]
            if singular:
                locks.append(low)
        elif len(allowed)==3 and not singular:
            data.append(allowed)
        else:
            return None,None,"conditional radical row"
    offset = read(law.offset ^ law.value(fixed))
    atoms = [dict() for _ in data]
    clauses, equations = [], []
    count = 0
    for outbit in locks:
        rhs, row = int(bool(offset & outbit)),0
        for names,values in zip(atoms,data):
            pattern = [bool(g & outbit) for _,g in values]
            ones = sum(pattern)
            if ones in (1,2):
                wanted = ones==1
                j = pattern.index(wanted)
                if j not in names:
                    count += 1
                    names[j] = count
                row ^= 1 << (names[j]-1)
            rhs ^= int(ones>=2)
        equations.append((row,rhs))
    # Derive all identifications on the actual indicator bits. If the remaining
    # distinct nonconstant observations are independent, a signed matching suffices.
    observed = linear_solution(count,equations)
    if observed is None:
        return False,None,"inconsistent observation links"
    forms,_ = observed
    dirs = {f >> 1 for f in forms if f >> 1}
    selected = None
    method = ""
    if len(independent(dirs)) == len(dirs):
        sites = []
        for i,names in enumerate(atoms):
            site = []
            for j in range(3):
                if j not in names:
                    site.append((-(3*i+j+1),0))
                else:
                    f = forms[names[j]-1]
                    site.append(((f >> 1) or None,f & 1))
            sites.append(site)
        result,selected = exact_one(sites,cap)
        if result is False:
            return False,None,"signed observation matching"
        if result:
            method = "signed observation matching"
        if result is None:
            result,selected,tag = solve_sites(sites,cap)
            if result is False:
                return False,None,"signed integer box: "+tag
            if result:
                method = "signed integer box: "+tag
    for names in atoms:
        clauses.extend((-a,-b) for a,b in combinations(names.values(),2))
        if len(names)==3:
            equations.append((sum(1 << (j-1) for j in names.values()),1))
    if selected is None:
        result,word,method = binary_parities(count,clauses,equations,cap)
        if not result:
            return result,None,method
        selected = []
        for names in atoms:
            chosen = next((j for j,v in names.items() if word >> (v-1) & 1),None)
            if chosen is None:
                chosen = next(j for j in range(3) if j not in names)
            selected.append(chosen)
    for values,j in zip(data,selected):
        fixed ^= values[j][0]
    linear = Span()
    used = []
    for p in parts:
        for w in p.radical_inputs:
            if linear.add(law.value(w) ^ law.polar(fixed,w)):
                used.append(w)
    rest,code = linear.reduce(law.offset ^ law.value(fixed))
    if rest:
        raise ArithmeticError("three-point residue model has no radical lift")
    return True,fixed ^ apply(used,code),method
