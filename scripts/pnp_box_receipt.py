"""Recover signed exact-one triples from source clauses and produce a replayable mod-three contradiction."""
from collections import Counter
from itertools import combinations
from pnp_box_lattice import modular_fibre


def certificate(raw, word=None):
    data = {"formula":[[[abs(v),v>0] for v in row] for row in raw],
            "ones":None,"sites":[],"keys":[],"pairs":[]}
    if word is not None:
        yes = {l for l in word if l>0}
        if not all(any((abs(l) in yes)==(l>0) for l in row) for row in raw):
            raise ValueError("word does not satisfy the original formula")
        data["ones"] = sorted(yes)
        return data
    source = {frozenset(row) for row in raw if not any(-l in row for l in row)}
    supports = sorted({tuple(sorted(abs(l) for l in row)) for row in source if len(row)==3})
    sites = []
    for names in supports:
        allowed = []
        for w in range(8):
            ban = [(-v if w>>j&1 else v) for j,v in enumerate(names)]
            if not any(frozenset(s) in source for k in range(4) for s in combinations(ban,k)):
                allowed.append(w)
        for flips in range(8):
            if all(bin(w^flips).count("1")==1 for w in allowed):
                sites.append(tuple(-v if flips>>j&1 else v for j,v in enumerate(names)))
    if not sites:
        return None
    keys = sorted({abs(l) for s in sites for l in s})
    cols = {v:[0]*len(sites) for v in keys}
    rhs = []
    for i,s in enumerate(sites):
        for l in s:
            cols[abs(l)][i] += 1 if l>0 else -1
        rhs.append(1-sum(l<0 for l in s))
    if all(sum(row)%3==0 for row in cols.values()) and sum(rhs)%3:
        weights = [1]*len(sites)
    else:
        answer = modular_fibre(len(sites),[(row,0) for row in cols.values()]+[(rhs,1)],3)
        if answer is None:
            return None
        weights = answer[0]
    chosen = [s for s,k in zip(sites,weights) for _ in range(k)]
    degrees = Counter(l for s in chosen for l in s)
    for v in keys:
        shared = min(degrees[v],degrees[-v])
        data["pairs"].extend([v]*shared)
        for l in (v,-v):
            count,rem = divmod(degrees[l]-shared,3)
            if rem:
                raise ArithmeticError("nonzero modular incidence")
            data["keys"].extend([[v,l>0] for _ in range(count)])
    for s in chosen:
        data["sites"].append({k:[abs(l),l>0] for k,l in zip(("a","b","c"),s)})
    if len(chosen)%3 == len(data["pairs"])%3:
        raise ArithmeticError("zero modular charge")
    return data
