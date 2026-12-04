"""Produce checked unit-propagation chains for private-choice projections of raw formulas."""
from collections import Counter
from itertools import combinations


def _propagate(database, goal):
    assigned = {-lit for lit in goal}
    trace = []
    while True:
        changed = False
        for idx,row in enumerate(database):
            if any(lit in assigned for lit in row):
                continue
            left = [lit for lit in row if -lit not in assigned]
            if not left:
                return [*trace,idx],assigned
            if len(left)==1:
                assigned.add(left[0])
                trace.append(idx)
                changed = True
        if not changed:
            return None,assigned


def certificate(raw,word=None,limit=None,*,complementary=False):
    from pnp_choice_projection import cnf_inputs,project,source_tables
    formula = [[[abs(l),l>0] for l in row] for row in raw]
    receipt = {"formula":formula,"ones":None,"steps":[]}
    if word is not None:
        ones = {v for v in word if v>0}
        if not all(any((abs(l) in ones)==(l>0) for l in row) for row in raw):
            raise ValueError("supplied word fails the original formula")
        receipt["ones"] = sorted(ones)
        return receipt
    db = [tuple(row) for row in raw]
    known = {frozenset(row) for row in db}
    if frozenset() in known:
        return receipt
    def add(clause,trace):
        db.append(tuple(clause))
        known.add(frozenset(clause))
        receipt["steps"].append([[[abs(l),l>0] for l in clause],trace])
    if complementary:
        # Resolving (C or v) with (C or not v) only makes subclauses of an input row.
        # The two original indices already form a unit trace under the negation of C.
        index = {frozenset(row):i for i,row in enumerate(db)
                 if len(row)==len(set(row)) and not any(-v in row for v in row)}
        for i,line in enumerate(db):
            row = frozenset(line)
            if len(row)!=len(line) or any(-v in row for v in row):
                continue
            for lit in line:
                core = row-{lit}
                other = index.get(core|{-lit})
                if other is not None and core not in known:
                    index[core] = len(db)
                    add(tuple(v for v in line if v!=lit),[i,other])
        if frozenset() in known:
            return receipt
    names,sites,_ = source_tables(raw)
    for site in sites:
        physical = [names[abs(l)-1] if l>0 else -names[abs(l)-1] for l in site]
        for a,b in combinations(physical,2):
            row = (-a,-b)
            if frozenset(row) not in known:
                proof,_ = _propagate(db,row)
                if proof is not None:
                    add(row,proof)
    _,inputs = cnf_inputs(raw)
    projection = project(len(names),inputs)
    priority = [] if projection is None else sorted({names[abs(l)-1] for row in projection.clauses for l in row})
    remaining = 4*(1+len(raw)+len(names)) if limit is None else limit
    # Explicit stack avoids tying legal source depth to the Python recursion limit.
    stack = [((),False)]
    while stack:
        goal,returning = stack.pop()
        if frozenset(goal) in known:
            continue
        proof,assigned = _propagate(db,goal)
        if proof is not None:
            add(goal,proof)
            continue
        if returning:
            raise ArithmeticError("the two proved children did not imply their parent")
        if remaining<=0:
            return None
        remaining -= 1
        residual = [tuple(l for l in row if -l not in assigned) for row in db if not any(l in assigned for l in row)]
        if not residual:
            return None
        minsize = min(map(len,residual))
        hits = Counter(abs(l) for row in residual if len(row)==minsize for l in row)
        key = next((v for v in priority if v not in assigned and -v not in assigned),None)
        if key is None:
            key = max(hits,key=lambda v:(hits[v],-v))
        stack.extend([(goal,True),(goal+(key,),False),(goal+(-key,),False)])
    return receipt if frozenset() in known else None
