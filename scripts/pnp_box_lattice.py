"""Integer lifts and exact one-coordinate images of a rational affine parametrization."""
from math import gcd, lcm


def bezout(a,b):
    x,y,u,v = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b,x,u,y,v = b,r,u,x-q*u,v,y-q*v
    return a,x,y


def modular_fibre(width, equations, modulus):
    """Return a particular word and generators in (Z/modulus)^width without factoring the modulus."""
    m = modulus
    A = [[v%m for v in row]+[rhs%m] for row,rhs in equations]
    transform = [[int(i==j) for j in range(width)] for i in range(width)]
    origin = [0]*width
    period = [1]*width
    k = 0
    while k<min(width,len(A)):
        pos = next(((i,j) for i in range(k,len(A)) for j in range(k,width) if A[i][j]),None)
        if pos is None:
            break
        i,j = pos
        A[k],A[i] = A[i],A[k]
        column_rows = A+transform
        for row in column_rows:
            row[k],row[j] = row[j],row[k]
        while True:
            for i in range(k+1,len(A)):
                a,b = A[k][k],A[i][k]
                if not b:
                    continue
                if b%a==0:
                    q = b//a
                    A[i][:] = [(v-q*u)%m for u,v in zip(A[k],A[i])]
                else:
                    g,s,t = bezout(a,b)
                    top,lower = A[k][:],A[i][:]
                    A[k][:] = [(s*u+t*v)%m for u,v in zip(top,lower)]
                    A[i][:] = [((a//g)*v-(b//g)*u)%m for u,v in zip(top,lower)]
            for j in range(k+1,width):
                a,b = A[k][k],A[k][j]
                if not b:
                    continue
                if b%a==0:
                    q = b//a
                    for row in column_rows:
                        row[j] = (row[j]-q*row[k])%m
                else:
                    g,s,t = bezout(a,b)
                    for row in column_rows:
                        u,v = row[k],row[j]
                        row[k],row[j] = (s*u+t*v)%m,((a//g)*v-(b//g)*u)%m
            if not any(row[k] for row in A[k+1:]):
                break
        a,b = A[k][k],A[k][-1]
        g = gcd(a,m)
        if b%g:
            return None
        period[k] = m//g
        if period[k]>1:
            origin[k] = b//g*pow(a//g,-1,period[k])%period[k]
        k += 1
    if any(row[-1] for row in A[k:]):
        return None
    base = [sum(a*b for a,b in zip(row,origin))%m for row in transform]
    directions = [tuple(row[j]*step%m for row in transform) for j,step in enumerate(period) if step<m]
    return base,directions


def coordinate_images(d, forms):
    """In coordinate i the simultaneous integer solutions project exactly to base_i + period_i Z."""
    m = 1
    for _,_,q in forms:
        m = lcm(m,q)
    if m==1:
        return [(h,gcd(*c.values()) if c else 0) for h,c,_ in forms]
    equations = []
    for h,c,q in forms:
        if q>1:
            scale = m//q
            equations.append(([scale*c.get(j,0) for j in range(d)],-scale*h))
    fibre = modular_fibre(d,equations,m)
    if fibre is None:
        return None
    base,generators = fibre
    result = []
    for h,c,q in forms:
        z = h+sum(v*base[j] for j,v in c.items())
        period = gcd(*(m*v for v in c.values())) if c else 0
        for col in generators:
            period = gcd(period,sum(v*col[j] for j,v in c.items()))
        if z%q or period%q:
            raise ArithmeticError("invalid simultaneous lattice lift")
        result.append((z//q,period//q))
    return result
