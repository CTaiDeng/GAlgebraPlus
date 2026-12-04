"""Generate a raw three-clause-width comparison with an exponential finite-quotient separation bound."""
from itertools import product


def comparison(d,agree=False):
    if d<1:
        raise ValueError("expected positive word length")
    rows = []
    def relation(keys,valid):
        for bits in product((0,1),repeat=len(keys)):
            if not valid(*bits):
                rows.append(tuple(-v if b else v for v,b in zip(keys,bits)))
    for i in range(1,d+1):
        a,b,x,y,z = [offset*d+i for offset in range(5)]
        for u,v in ((a,b),(a,x),(b,y)):
            rows.extend(((u,-v),(-u,v)))
        relation((x,y,z),lambda p,q,r:p^q==r)
    head = 4*d+1
    for i in range(2,d+1):
        key = 5*d+i-1
        relation((head,4*d+i,key),lambda p,q,r:(p|q)==r)
        head = key
    rows.append((-head if agree else head,))
    return rows


def extension(left,right):
    d = len(left)
    if d<1 or len(right)!=d or any(b not in (0,1) for b in (*left,*right)):
        raise ValueError("expected equal-length nonempty Boolean words")
    diffs = tuple(a^b for a,b in zip(left,right))
    value = diffs[0]
    word = [*left,*right,*left,*right,*diffs]
    for b in diffs[1:]:
        value |= b
        word.append(value)
    return tuple(word)


if __name__=="__main__":
    import argparse
    from pathlib import Path
    from pnp_dual_numbers import write_dimacs
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension",type=int)
    parser.add_argument("destination",type=Path)
    parser.add_argument("--agree",action="store_true",help="use the satisfiable comparison as a positive control")
    args = parser.parse_args()
    write_dimacs(comparison(args.dimension,args.agree),args.destination)
