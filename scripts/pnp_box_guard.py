"""A signed exact-one presentation with explicit rational and integer lifts above every original word."""
from dataclasses import dataclass
from fractions import Fraction

from pnp_dual_numbers import site_chart,split_occurrences


@dataclass
class GuardedSites:
    sites: list
    readers: dict
    original: dict
    extras: tuple
    switch: int
    half: int
    other_half: int
    defect: int
    selectors: list
    definitions: list
    aliases: dict

    def lift(self, given, mode):
        """mode 'box' or 'lattice' lifts every Boolean source; 'model' requires a satisfying word."""
        if mode not in ("box","lattice","interior","model"):
            raise ValueError("invalid lift")
        values = {i:(Fraction(1,2) if mode=="interior" else given[v]) for v,i in self.original.items()}
        values.update((i,Fraction(1,2) if mode=="interior" else 0) for i in self.extras)
        values[self.switch] = 0 if mode=="model" else Fraction(1,2) if mode=="interior" else 1
        values[self.half] = {"box":Fraction(1,2),"lattice":1,"interior":Fraction(1,8),"model":0}[mode]
        for row,p,q in self.selectors:
            if mode=="model":
                truth = [1-values[k] if neg else values[k] for k,neg in row]
                if 1 not in truth:
                    return None
                first = truth.index(1)
                values[p],values[q] = int(first==0),int(first==1)
            elif mode=="interior":
                values[p]=values[q]=Fraction(1,6)
            else:
                values[p]=values[q]=0
        for key,offset,terms in self.definitions:
            values[key] = offset+sum(coeff*values[k] for k,coeff in terms)
        values.update((key,values[parent]) for key,parent in self.aliases.items())
        return {k:values[k] for row in self.sites for k,_ in row if k is not None}


def guarded_sites(raw):
    raw = [tuple(row) for row in raw]
    if any(len(row)>3 or 0 in row for row in raw):
        raise ValueError("expected width at most three and nonzero literals")
    names = sorted({abs(v) for row in raw for v in row})
    ids = {v:i+1 for i,v in enumerate(names)}
    counter = len(ids)
    sites,definitions,selectors,extra = [],[],[],[]
    def fresh():
        nonlocal counter
        counter += 1
        return counter
    def affine(offset,terms):
        v = fresh()
        definitions.append((v,offset,terms))
        return v
    t,u = fresh(),fresh()
    v = affine(0,((t,1),(u,-1)))
    s = affine(0,((v,1),(u,-1)))
    r = affine(1,((t,-1),(s,-1)))
    sites.extend([[(u,0),(v,0),(t,1)],[(u,0),(v,1),(s,0)],[(t,0),(s,0),(r,0)]])
    inputs = []
    for clause in raw:
        row = [(ids[abs(l)],int(l<0)) for l in clause]
        if row:
            inputs.append(row+[row[-1]]*(3-len(row)))
        else:
            dummy = fresh()
            extra.append(dummy)
            inputs.extend([[(dummy,0)]*3,[(dummy,1)]*3])
    for row in inputs:
        p,q = fresh(),fresh()
        selectors.append((row,p,q))
        a = affine(0,((p,1),(q,1)))
        w = affine(1,((a,-1),(t,-1)))
        sites.extend([[(p,0),(q,0),(a,1)],[(a,0),(w,0),(t,0)]])
        for j,f in enumerate((p,q,w)):
            name,sign = row[j]
            for k,neg in [*row[:j],(name,1-sign)]:
                z = affine(1-neg,((f,-1),(k,2*neg-1)))
                sites.append([(f,0),(k,neg),(z,0)])
    aliases = {}
    sites,readers = split_occurrences(sites,ids,aliases)
    return GuardedSites(sites,readers,ids,tuple(extra),t,u,v,s,selectors,definitions,aliases)


def guarded_chart(raw):
    data = guarded_sites(raw)
    return site_chart(data.sites,data.readers)
