"""Decompose a vector-valued alternating polar form by its intrinsic centroid over F2."""
from dataclasses import dataclass

from pnp_field_pencil import Span, apply, compose, indices, inverse
from pnp_quadratic_fibres import insert, linear_solution


def independent(values):
    span = Span()
    return tuple(v for v in values if span.add(v))


def relations(columns):
    """Basis of all binary linear relations, with the original column numbering."""
    pivots = {}
    kernel = []
    for i, value in enumerate(columns):
        mask = 1 << i
        while value:
            k = value.bit_length()-1
            if k not in pivots:
                pivots[k] = value, mask
                break
            row, code = pivots[k]
            value ^= row
            mask ^= code
        if not value:
            kernel.append(mask)
    return tuple(kernel)


def pack(columns, width):
    return sum(col << (i*width) for i, col in enumerate(columns))


def sum_maps(maps, code, width):
    answer = [0] * width
    for i in indices(code):
        for j, col in enumerate(maps[i]):
            answer[j] ^= col
    return tuple(answer)


class Law:
    """value(v) is f(v)+f(0). Each edge stores the entire output vector."""
    def __init__(self, n, polys):
        self.n, self.r = n, len(polys)
        self.offset = 0
        self.linear = [0] * n
        self.edges = [dict() for _ in range(n)]
        for k, poly in enumerate(polys):
            for term in poly:
                if not term:
                    self.offset |= 1 << k
                elif not term & (term-1):
                    self.linear[term.bit_length()-1] |= 1 << k
                else:
                    i, j = indices(term)
                    self.edges[i][j] = self.edges[i].get(j, 0) | (1 << k)
                    self.edges[j][i] = self.edges[i][j]

    def value(self, v):
        total = apply(self.linear, v)
        for i in indices(v):
            for j, col in self.edges[i].items():
                if i < j and v >> j & 1:
                    total ^= col
        return total

    def polar(self, u, v):
        total = 0
        for i in indices(u):
            for j, col in self.edges[i].items():
                if v >> j & 1:
                    total ^= col
        return total


@dataclass(frozen=True)
class Component:
    kind: str
    inputs: tuple
    outputs: tuple
    degree: int
    # On a field plane these give the two K-lines in the original input.
    left: tuple = ()
    right: tuple = ()
    radical_inputs: tuple = ()
    radical_outputs: tuple = ()


def centroid(B, n, r):
    # B(v,e_j)_k consists of n binary coefficients. Choose an observation
    # basis so that the input action is determined by the output action U.
    span = Span()
    selected = []
    observations = []
    for j in range(n):
        for k in range(r):
            row = sum(((B[i][j] >> k) & 1) << i for i in range(n))
            if span.add(row):
                selected.append((j,k))
            observations.append(span.coords(row))
    if len(selected) != n:
        raise ValueError("polar form has a nonzero common radical")

    eqs = {}
    for i in range(n):
        base = tuple(B[i][j] << (k*r) for j,k in selected)
        for index, how in enumerate(observations):
            j,k = divmod(index,r)
            row = (B[i][j] << (k*r)) ^ apply(base, how)
            insert(row, eqs)
    forms, dim = linear_solution(r*r, ((v,0) for v in eqs.values()))
    basis = [0] * dim
    for bit, f in enumerate(forms):
        for i in indices(f >> 1):
            basis[i] |= 1 << bit
    obscols = tuple(sum(((B[i][j] >> k) & 1) << p for p,(j,k) in enumerate(selected))
                    for i in range(n))
    read = inverse(obscols)
    mask = (1 << r)-1
    input_ops, output_ops = [], []
    for code in basis:
        rows = [(code >> (k*r)) & mask for k in range(r)]
        output_ops.append(tuple(sum(((row >> j) & 1) << k for k,row in enumerate(rows))
                                for j in range(r)))
        input_ops.append(tuple(apply(read, sum((bin(B[i][j] & rows[k]).count("1") % 2) << p
                                               for p,(j,k) in enumerate(selected))) for i in range(n)))
    return input_ops, output_ops


def split_piece(law, inputs, outputs):
    n, r = len(inputs), len(outputs)
    if r == 1:
        if n == 2:
            return [Component("field",inputs,outputs,1,inputs[:1],inputs[1:])]
        return [Component("other",inputs,outputs,1)]
    coords = Span()
    for v in outputs:
        coords.add(v)
    B = [[coords.coords(law.polar(x,y)) for y in inputs] for x in inputs]
    src, dst = centroid(B,n,r)
    dim = len(dst)
    algebra = Span()
    for op in dst:
        if not algebra.add(pack(op,r)):
            raise ArithmeticError("centroid output action is not faithful")

    def mul(a,b):
        product = compose(sum_maps(dst,a,r),sum_maps(dst,b,r))
        return algebra.coords(pack(product,r))

    unit = algebra.coords(pack(tuple(1 << k for k in range(r)),r))
    squares = tuple(mul(1 << k,1 << k) for k in range(dim))
    fixed = relations([v ^ (1 << k) for k,v in enumerate(squares)])
    pieces = [unit]
    for idempotent in fixed:
        new = []
        for e in pieces:
            a = mul(e,idempotent)
            new.extend(p for p in (a,e ^ a) if p)
        pieces = new

    answer = []
    for e in pieces:
        local = independent(mul(e,1 << k) for k in range(dim))
        degree = len(local)
        nil = relations([apply(squares,a) for a in local])
        vin = independent(sum_maps(src,e,n))
        cout = independent(sum_maps(dst,e,r))
        ambient_in = tuple(apply(inputs,v) for v in vin)
        ambient_out = tuple(apply(outputs,c) for c in cout)
        kind = "other"
        if len(cout) == degree and len(vin) == 2*degree:
            if not nil:
                field_ops = [sum_maps(src,a,n) for a in local]
                left = tuple(apply(op,vin[0]) for op in field_ops)
                line = Span()
                for v in left:
                    line.add(v)
                other = next(v for v in vin if line.reduce(v)[0])
                right = tuple(apply(op,other) for op in field_ops)
                answer.append(Component("field",ambient_in,ambient_out,degree,
                                        tuple(apply(inputs,v) for v in left),
                                        tuple(apply(inputs,v) for v in right)))
                continue
            if degree == 2 and len(nil) == 1:
                radical = apply(local,nil[0])
                rad_v = independent(sum_maps(src,radical,n))
                rad_c = independent(sum_maps(dst,radical,r))
                if len(rad_v) == 2 and len(rad_c) == 1:
                    answer.append(Component("dual",ambient_in,ambient_out,degree,
                                            radical_inputs=tuple(apply(inputs,v) for v in rad_v),
                                            radical_outputs=tuple(apply(outputs,c) for c in rad_c)))
                    continue
        answer.append(Component(kind,ambient_in,ambient_out,degree))
    return answer


def components(law):
    """Visible disjoint input groups with independent polar images can be processed separately."""
    unseen = set(range(law.n))
    pieces = []
    union = Span()
    direct = True
    while unseen:
        i = min(unseen)
        unseen.remove(i)
        block, queue = [], [i]
        while queue:
            i = queue.pop()
            block.append(i)
            for j in law.edges[i]:
                if j in unseen:
                    unseen.remove(j)
                    queue.append(j)
        values = independent(v for i in block for j,v in law.edges[i].items() if i < j)
        for v in values:
            if not union.add(v):
                direct = False
        pieces.append((tuple(1 << i for i in sorted(block)),values))
    if len(union.pivots) != law.r:
        raise ValueError("some output combination has zero polar form")
    if not direct:
        pieces = [(tuple(1 << i for i in range(law.n)),tuple(1 << k for k in range(law.r)))]
    return [part for ins,outs in pieces for part in split_piece(law,ins,outs)]
