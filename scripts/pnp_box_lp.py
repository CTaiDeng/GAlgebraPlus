"""Exact feasibility of integer half-spaces in a unit box, with rational pivoting and a bounded ellipsoid fallback."""
from fractions import Fraction
from math import isqrt


def dot(a,b):
    return sum(x*y for x,y in zip(a,b) if x and y)


def phase_one(d, rows, pivot_cap):
    """Maximize minus a common artificial violation. Check the primal or dual endpoint."""
    m = len(rows)
    basic = list(range(d,d+m))
    nonbasic = [*range(d),-1]
    tab = [[Fraction(x) for x in (*a,-1,b)] for a,b in rows]
    costs = [Fraction(0)]*d+[Fraction(1),Fraction(0)]
    tab.append(costs)

    def pivot(i,j):
        line = tab[i]
        div = line[j]
        norm = [x/div for x in line]
        for k,row in enumerate(tab):
            if k == i or not row[j]:
                continue
            scale = row[j]
            for h,x in enumerate(norm):
                if x and h != j:
                    row[h] -= scale*x
            row[j] = -scale/div
        norm[j] = 1/div
        tab[i] = norm
        basic[i],nonbasic[j] = nonbasic[j],basic[i]

    i = min(range(m),key=lambda i:tab[i][-1])
    if tab[i][-1] >= 0:
        return True,(0,)*d
    if not pivot_cap:
        return None,None
    pivot(i,d)
    for _ in range(pivot_cap):
        entering = [j for j,v in enumerate(tab[-1][:-1]) if v<0]
        if not entering:
            if tab[-1][-1] < 0:
                dual = [0]*m
                for j,var in enumerate(nonbasic):
                    if var >= d:
                        dual[var-d] = tab[-1][j]
                if (any(t<0 for t in dual) or sum(t*b for t,(_,b) in zip(dual,rows))>=0 or
                        any(sum(t*a[j] for t,(a,_) in zip(dual,rows))<0 for j in range(d))):
                    raise ArithmeticError("invalid rational infeasibility certificate")
                return False,None
            point = [0]*d
            for i,var in enumerate(basic):
                if 0<=var<d:
                    point[var] = tab[i][-1]
            if any(x<0 for x in point) or any(dot(a,point)>b for a,b in rows):
                raise ArithmeticError("invalid rational feasible point")
            return True,tuple(point)
        j = min(entering,key=lambda j:nonbasic[j])
        leaving = [i for i,row in enumerate(tab[:-1]) if row[j]>0]
        if not leaving:
            raise ArithmeticError("unbounded artificial objective")
        i = min(leaving,key=lambda i:(tab[i][-1]/tab[i][j],basic[i]))
        pivot(i,j)
    return None,None


def dyadic_floor(x, places):
    return (x.numerator << places)//x.denominator


def ellipsoid(d, rows):
    """Exact yes/no from a thickened box. Dyadic enclosing updates keep every operand polynomial in the input."""
    if d<2:
        raise ValueError("ellipsoid requires dimension at least two")
    height = max(1,max(max([abs(b),*(abs(x) for x in a)]) for a,b in rows))
    gap_bits = 2+(d+1)*((d+1)*height).bit_length()
    slack = Fraction(1,1<<gap_bits)
    radius = 4*d
    steps = 1+4*d*d*(2+gap_bits+(radius*d*height).bit_length())
    # Store a single dyadic denominator for the whole shape and for the centre.
    Q = [[radius*radius if i==j else 0 for j in range(d)] for i in range(d)]
    center = [0]*d
    den = 1
    eps = Fraction(1,64*d*d)
    for step in range(steps):
        cut = next((a for a,b in rows if (dot(a,center)-b*den)*slack.denominator>den),None)
        if cut is None:
            return True
        v = [dot(row,cut) for row in Q]
        norm = dot(cut,v)
        if norm<=0:
            raise ArithmeticError("nonpositive ellipsoid shape")
        # The exact support is sqrt(norm/den). An upward dyadic enclosure suffices.
        places = max(0,den.bit_length()-norm.bit_length()+2)+(64*d*d).bit_length()+2
        s = 1+isqrt((norm << (2*places))//den)
        root = Fraction(s,1<<places)
        bits = 2*(step+1)+24+8*d.bit_length()
        next_den = 1<<bits
        center = [dyadic_floor(Fraction(x,den)-Fraction(y,den*(d+1))/root,bits) for x,y in zip(center,v)]
        factor = (1+2*eps)**2*Fraction(d*d,(d*d-1)*den)
        # The following rational numerator is shared by all entries before rounding.
        scale = factor*Fraction(next_den,(d+1)*norm)
        for i in range(d):
            for j in range(i,d):
                entry = scale.numerator*((d+1)*norm*Q[i][j]-2*v[i]*v[j])//scale.denominator
                Q[i][j] = Q[j][i] = entry+(d if i==j else 0)
        den = next_den
    return False


def feasible(d, inequalities, pivot_cap=None):
    """The d nonnegative coordinates are additionally bounded by one. None as a point denotes an exact decision only."""
    rows = {}
    for a,b in inequalities:
        a = tuple(a)
        if not any(a):
            if b<0:
                return False,None
            continue
        if len(a)!=d:
            raise ValueError("wrong inequality dimension")
        rows[a] = min(b,rows.get(a,b))
    if d==0:
        return True,()
    for i in range(d):
        a = tuple(int(j==i) for j in range(d))
        neg = tuple(-v for v in a)
        rows[a] = min(rows.get(a,1),1)
        rows[neg] = min(rows.get(neg,0),0)
    if d==1:
        low = max(Fraction(b,a[0]) for a,b in rows.items() if a[0]<0)
        high = min(Fraction(b,a[0]) for a,b in rows.items() if a[0]>0)
        return (True,(low,)) if low<=high else (False,None)
    rows = list(rows.items())
    if pivot_cap is None:
        pivot_cap = 2*(1+d+len(rows))**2
    answer,point = phase_one(d,rows,pivot_cap)
    if answer is not None:
        return answer,point
    return ellipsoid(d,rows),None
