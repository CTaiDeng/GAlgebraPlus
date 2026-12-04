"""Encode a raw width-three CNF as one full multiplication equation over binary dual-number factors."""
import argparse
from dataclasses import dataclass
from collections import defaultdict
from pathlib import Path
import sys

from pnp_median_frame import dimacs
from pnp_field_pencil import indices


@dataclass(frozen=True)
class DualChart:
    blocks: int
    free_power: int
    polys: list
    stores: tuple


def encode(raw):
    rows = [tuple(row) for row in raw]
    if any(len(row)>3 or 0 in row for row in rows):
        raise ValueError("expected width at most three and nonzero literal names")
    names = sorted({abs(v) for row in rows for v in row})
    polys = []

    def block_index():
        first = 2*len(polys)
        return tuple(1 << (first+j) for j in range(4))

    def block(locked, tau):
        # X=a+p*epsilon, Y=b+q*epsilon, epsilon^2=0.
        a,b,p,q = block_index()
        polys.append({a|b,0} if locked else {a|b})
        polys.append({a|q,b|p,p,q} ^ tau)
        return a,b

    def lock(linear):
        block(True,linear)

    def storage():
        a,b = block(False,set())
        lock({b})
        return a

    stores = {v:storage() for v in names}
    for row in rows:
        literals = [({stores[abs(v)]} if v>0 else {stores[abs(v)],0}) for v in row]
        if not literals:
            literals = [set()]
        while len(literals)<3:
            literals.append(literals[-1])
        a,b = block(False,set())
        colors = ({a,b,0},{a},{b})
        for j,color in enumerate(colors):
            # Select exactly the first true literal, for a unique residue extension.
            for forbidden in [*literals[:j],literals[j] ^ {0}]:
                u,v = block(False,set())
                lock({u} ^ color)
                lock({v} ^ forbidden)
    return DualChart(len(polys)//2,3*len(names)+31*len(rows),polys,
                     tuple((v,frozenset((a,))) for v,a in stores.items()))


def limited_sites(raw):
    """Signed exact-one sites; every nonconstant observation finally occurs at most three times."""
    rows = [tuple(row) for row in raw]
    if any(len(row)>3 or 0 in row for row in rows):
        raise ValueError("expected width at most three and nonzero literal names")
    names = sorted({abs(v) for row in rows for v in row})
    readers = {v:i+1 for i,v in enumerate(names)}
    last = len(names)
    def fresh():
        nonlocal last
        last += 1
        return last
    sites = []
    for row in rows:
        literals = [(readers[abs(v)],int(v<0)) for v in row] or [(None,0)]
        while len(literals)<3:
            literals.append(literals[-1])
        flags = [fresh() for _ in range(3)]
        sites.append([(v,0) for v in flags])
        for j,f in enumerate(flags):
            v,neg = literals[j]
            for bad in [*literals[:j],(v,1^neg)]:
                sites.append([(f,0),bad,(fresh(),0)])
    return split_occurrences(sites,readers)


def split_occurrences(sites, readers, aliases=None):
    """Copy frequently observed bits around an equality cycle, preserving every assignment."""
    last = max((v for row in sites for v,_ in row if v is not None),default=0)
    def fresh():
        nonlocal last
        last += 1
        return last
    uses = defaultdict(list)
    for i,row in enumerate(sites):
        for j,(v,neg) in enumerate(row):
            if v is not None:
                uses[v].append((i,j))
    first = {}
    for v,occurrences in uses.items():
        if len(occurrences)<=3:
            continue
        copies = [fresh() for _ in occurrences]
        if aliases is not None:
            aliases.update((key,v) for key in copies)
        first[v] = copies[0]
        for new,(i,j) in zip(copies,occurrences):
            sites[i][j] = new,sites[i][j][1]
        for a,b in zip(copies,copies[1:]+copies[:1]):
            sites.append([(a,0),(b,1),(None,0)])
    return sites,{v:first.get(key,key) for v,key in readers.items()}


def site_chart(sites, readers=None):
    """Equate signed local color bits using one locked dual-number block per link."""
    polys,links,ref = [],[],{}
    for i,site in enumerate(sites):
        if len(site)!=3:
            raise ValueError("each residue site must have exactly three labeled positions")
        a,b,p,q = [1 << (4*i+j) for j in range(4)]
        polys.extend([{a|b},{a|q,b|p,p,q}])
        for (key,neg),color in zip(site,({a,b,0},{a},{b})):
            obs = color ^ ({0} if neg else set())
            if key is None:
                links.append(obs)
            elif key in ref:
                links.append(obs ^ ref[key])
            else:
                ref[key] = obs
    for row in links:
        first = 2*len(polys)
        a,b,p,q = [1 << (first+j) for j in range(4)]
        polys.extend([{a|b,0},{a|q,b|p,p,q} ^ row])
    stores = tuple((v,frozenset(ref[k])) for v,k in (readers or {}).items())
    return DualChart(len(polys)//2,len(sites)+2*len(links),polys,stores)


def encode_limited(raw):
    sites,readers = limited_sites(raw)
    return site_chart(sites,readers)


def to_cnf(n, polys):
    """Private AND and XOR gates have a unique extension for each data word."""
    rows = []
    last = n
    wires = {}
    used = set()
    def relation(names, bad):
        for word in range(1 << len(names)):
            if bad(word):
                rows.append(tuple(-v if word >> i & 1 else v for i,v in enumerate(names)))
    for poly in polys:
        terms = []
        for monomial in sorted(poly - {0}):
            axes = [i+1 for i in indices(monomial)]
            used.update(axes)
            if len(axes)==1:
                terms.append(axes[0])
            elif len(axes)==2:
                if monomial not in wires:
                    last += 1
                    relation([*axes,last],lambda w:(w>>2) != int(w & 3 == 3))
                    # Keep a parity row on (x,y,xy) distinct from the AND gate's support.
                    relation([last,last+1],lambda w:w in (1,2))
                    last += 1
                    wires[monomial] = last
                terms.append(wires[monomial])
            else:
                raise ValueError("expected a quadratic system")
        while len(terms)>3:
            a,b = terms[:2]
            last += 1
            relation([a,b,last],lambda w:bin(w).count("1") % 2 == 1)
            terms = terms[2:]+[last]
        rhs = int(0 in poly)
        relation(terms,lambda w:bin(w).count("1") % 2 != rhs)
    rows.extend((v,-v) for v in range(1,n+1) if v not in used)
    return rows


def write_dimacs(rows, path):
    biggest = max((abs(v) for row in rows for v in row),default=0)
    with path.open("w",encoding="utf8",newline="\n") as output:
        output.write(f"p cnf {biggest} {len(rows)}\n")
        for row in rows:
            output.write(" ".join(map(str,(*row,0)))+"\n")


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("destination",type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--three-occurrences",action="store_true",
                        help="use pairwise signed observation links with at most three site occurrences per name")
    mode.add_argument("--one-defect",action="store_true",
                      help="produce a three-occurrence chart with a two-fractional-coordinate vertex above every source word")
    args = parser.parse_args()
    if args.source.resolve()==args.destination.resolve():
        parser.error("source and destination must differ")
    raw = dimacs(args.source)
    if args.one_defect:
        from pnp_box_guard import guarded_chart
        chart = guarded_chart(raw)
    else:
        chart = encode_limited(raw) if args.three_occurrences else encode(raw)
    rows = to_cnf(4*chart.blocks,chart.polys)
    write_dimacs(rows,args.destination)
    print(f"{chart.blocks} dual-number factors, {len(rows)} clauses, model multiplier 2^{chart.free_power}")


if __name__ == "__main__":
    main()
