"""Recognize a finite field from mixed quadratic coefficients and read its zero fibre."""
from collections import defaultdict, deque
from math import gcd


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def apply(columns, x):
    out = 0
    for j in indices(x):
        out ^= columns[j]
    return out


def compose(left, right):
    return tuple(apply(left, col) for col in right)


class Span:
    def __init__(self):
        self.pivots = {}

    def reduce(self, v):
        code = 0
        while v:
            i = v.bit_length()-1
            if i not in self.pivots:
                break
            col, tag = self.pivots[i]
            v ^= col
            code ^= tag
        return v, code

    def add(self, v):
        rest, code = self.reduce(v)
        if not rest:
            return False
        self.pivots[rest.bit_length()-1] = rest, code ^ (1 << len(self.pivots))
        return True

    def coords(self, v):
        rest, code = self.reduce(v)
        if rest:
            raise ValueError("outside the column space")
        return code


def inverse(cols):
    span = Span()
    if not all(span.add(c) for c in cols):
        return None
    return tuple(span.coords(1 << i) for i in range(len(cols)))


class Field:
    """Basis coordinates on X, with 1_K the first coordinate vector."""
    def __init__(self, mult):
        self.r = len(mult)
        self.mult = mult
        self.square = tuple(col[i] for i, col in enumerate(mult))

    def mul(self, a, b):
        result = 0
        for i in indices(a):
            result ^= apply(self.mult[i], b)
        return result

    def power(self, a, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = self.mul(result, a)
            a = apply(self.square, a)
            exponent >>= 1
        return result

    def trace(self, a):
        return bin(a & self.trace_mask).count("1") % 2


def recover(generators):
    r = len(generators[0])
    identity = tuple(1 << j for j in range(r))
    if any(compose(g, h) != compose(h, g) for i, g in enumerate(generators) for h in generators[:i]):
        return None
    orbit = Span()
    orbit.add(1)
    maps = [identity]
    pending = deque(maps)
    while pending and len(maps) < r:
        old = pending.popleft()
        for g in generators:
            v = apply(g, old[0])
            if orbit.add(v):
                new = compose(g, old)
                maps.append(new)
                pending.append(new)
    if len(maps) != r:
        return None
    mult = []
    for j in range(r):
        matrix = [0] * r
        for k in indices(orbit.coords(1 << j)):
            for i, v in enumerate(maps[k]):
                matrix[i] ^= v
        mult.append(tuple(matrix))
    field = Field(tuple(mult))
    fixed = Span()
    for i, v in enumerate(field.square):
        fixed.add(v ^ (1 << i))
    if inverse(field.square) is None or len(fixed.pivots) != r-1:
        return None
    field.trace_mask = 0
    for i in range(r):
        t, trace = 1 << i, 0
        for _ in range(r):
            trace ^= t
            t = apply(field.square, t)
        if trace not in (0, 1):
            raise ArithmeticError("absolute trace outside the prime field")
        field.trace_mask |= trace << i
    return field


def add_term(poly, exp, coeff):
    value = poly.get(exp, 0) ^ coeff
    if value:
        poly[exp] = value
    else:
        poly.pop(exp, None)


def sparse_frobenius(field, poly, steps, order):
    for _ in range(steps):
        poly = {(e << 1) % order: apply(field.square, v) for e, v in poly.items()}
    return poly


def sparse_trace(field, poly, order, step=1):
    result = {}
    for _ in range(field.r // step):
        for exp, coeff in poly.items():
            add_term(result, exp, coeff)
        poly = sparse_frobenius(field, poly, step, order)
    return result


def sparse_product(field, a, b, order):
    result = {}
    for i, v in a.items():
        for j, w in b.items():
            add_term(result, (i+j) % order, field.mul(v, w))
    return result


def fibre_indicator(field, j, a, b, dirs, outputs, const):
    r = field.r
    d = len(dirs)
    order = (1 << r) - 1
    ia = field.power(a, order-1)
    base = field.mul(b, ia)
    basis = [field.mul(h, ia) for h in dirs]
    values = [field.mul(v, ia) for v in outputs]
    c = field.mul(const, ia)
    span = Span()
    if not all(span.add(v) for v in basis):
        return None
    has_zero = span.reduce(base)[0] == 0
    for i in range(r):
        if span.add(1 << i):
            basis.append(1 << i)
    pairing = tuple(sum(field.trace(field.mul(1 << i, v)) << k for k, v in enumerate(basis))
                    for i in range(r))
    dual = inverse(pairing)
    if dual is None:
        raise ArithmeticError("degenerate finite-field trace pairing")
    for i, v in enumerate(values):
        if field.trace(field.mul(dual[i], base)):
            c ^= v
    extension = {0: c} if c else {}
    for i, v in enumerate(values):
        coeff = dual[i]
        for k in range(r):
            add_term(extension, (1 << k) % order, field.mul(v, coeff))
            coeff = apply(field.square, coeff)
    mask = {0: 1}
    for dual_dir in dual[d:]:
        factor = sparse_trace(field, {1: dual_dir}, order)
        add_term(factor, 0, 1 ^ field.trace(field.mul(dual_dir, base)))
        mask = sparse_product(field, mask, factor, order)
    g = gcd(r, j)
    if g == 1:
        offset = 1 + pow((1 << j)-1, -1, order)
        character = sparse_trace(field, {(e-offset) % order: v for e, v in extension.items()}, order)
    else:
        q = 1 << j
        k = (1 << g)-1
        # A nonsingular parameter gives one solution for every right hand side.
        if sparse_product(field, mask, {0: 1, order // k: 1}, order):
            return True, None, "field Frobenius: regular parameter"
        if g > r-d:
            # A coset of this size avoiding zero cannot fit in the power subgroup.
            if not has_zero:
                raise ArithmeticError("field subgroup cardinality contradicted")
            return True, None, "field Frobenius: zero parameter"
        def pullback(poly, shift):
            result = {}
            for e, value in poly.items():
                add_term(result, (e*(q-1)+shift) % order, value)
            return result
        mask = pullback(mask, 0)
        rel = sparse_trace(field, pullback(extension, -q), order, g)
        character = {0: 1}
        for _ in range(g):
            character = sparse_product(field, character, rel, order)
            rel = sparse_frobenius(field, rel, 1, order)
    add_term(character, 0, 1)
    good = sparse_product(field, mask, character, order)
    if not good:
        return has_zero, int(has_zero), "field trace: empty nonzero support"
    if good == mask:
        count = (1 << g) * ((1 << d)-int(has_zero)) + int(has_zero)
        return True, count, "field trace: full nonzero support"
    return True, None, "field trace: mixed nonzero support"


def quadratic_trace_count(field, a, b, dirs, outputs, const):
    """Fit an affine linearized extension whose reciprocal trace terms cancel."""
    from pnp_quadratic_fibres import gauss
    r = field.r
    ia = field.power(a, (1 << r)-2)
    base = field.mul(b, ia)
    steps = [field.mul(h, ia) for h in dirs]
    values = [field.mul(v, ia) for v in (const, *outputs)]
    def pack(values):
        return sum(v << (i*r) for i, v in enumerate(values))
    powers = [base, *steps]
    span = Span()
    selected = []
    for kind in range(4):
        for i in range(r):
            unit = 1 << i
            column = [field.mul(unit, v) for v in powers]
            if kind == 0:
                column[0] ^= field.square[i]
            if span.add(pack(column)):
                selected.append(1 << (kind*r+i))
        powers = [apply(field.square, v) for v in powers]
    rest, coordinates = span.reduce(pack(values))
    if rest:
        return None
    solution = apply(selected, coordinates)
    mask = (1 << r)-1
    a1, a2, a3 = [(solution >> (i*r)) & mask for i in (1,2,3)]
    linear = field.power(a2, 1 << (r-1))
    cubic = field.power(a3, 1 << (r-1))
    def phase(u):
        cube = field.mul(u, apply(field.square, u))
        return field.trace(a1 ^ field.mul(linear, u) ^ field.mul(cubic, cube))
    d = len(steps)
    origin = phase(base)
    odd = {0} if origin else set()
    singles = [phase(base ^ h) for h in steps]
    for i, h in enumerate(steps):
        if singles[i] ^ origin:
            odd.add(1 << i)
        for j in range(i):
            if phase(base ^ h ^ steps[j]) ^ singles[i] ^ singles[j] ^ origin:
                odd.add((1 << i) | (1 << j))
    count = (1 << d) + gauss(d, odd)
    parameters = Span()
    for h in steps:
        parameters.add(h)
    if parameters.reduce(base)[0] == 0:
        count += 1 if phase(0) else -1
    return bool(count), count, "field trace: quadratic parameter count"


def solve_field(field, dirs, left, right, const, codimension):
    r, d = field.r, len(dirs)
    unit_value = left[0]
    if all(v == field.mul(unit_value, 1 << i) for i, v in enumerate(left)):
        # At most one parameter makes the x-coefficient vanish.
        span = Span()
        for h in dirs:
            span.add(h)
        rest, word = span.reduce(unit_value)
        count = 1 << d
        if not rest:
            count += ((1 << r) if apply(right, word) == const else 0) - 1
        return bool(count), count, "field scalar"
    power = tuple(1 << i for i in range(r))
    for j in range(1, r if r-d <= codimension else min(2, r)):
        power = compose(field.square, power)
        i = next((k for k, v in enumerate(power) if v != 1 << k), None)
        if i is None:
            continue
        delta = power[i] ^ (1 << i)
        num = left[i] ^ field.mul(unit_value, 1 << i)
        a = field.mul(num, field.power(delta, (1 << r)-2))
        b = unit_value ^ a
        if not a or not all(v == field.mul(a, power[k]) ^ field.mul(b, 1 << k)
                            for k, v in enumerate(left)):
            continue
        reply = fibre_indicator(field, j, a, b, dirs, right, const) if r-d <= codimension else None
        if j == 1 and (reply is None or reply[1] is None):
            exact = quadratic_trace_count(field, a, b, dirs, right, const)
            if exact is not None:
                return exact
        if reply is not None:
            return reply
    if d == r:
        return True, None, "field full polar rank"
    return None


def field_root(n, polys, codimension=2):
    if codimension < 0:
        raise ValueError("negative field codimension")
    r = len(polys)
    edges = defaultdict(int)
    linear = [0] * n
    const = 0
    for i, poly in enumerate(polys):
        for m in poly:
            if not m:
                const ^= 1 << i
            elif not m & (m-1):
                linear[m.bit_length()-1] ^= 1 << i
            else:
                edges[tuple(indices(m))] ^= 1 << i
    if not edges or n - r not in range(1, r+1):
        return None
    graph = [set() for _ in range(n)]
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    colors = {0: 0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in graph[i]:
            if j not in colors:
                colors[j] = colors[i] ^ 1
                todo.append(j)
            elif colors[i] == colors[j]:
                return None
    if len(colors) != n:
        return None
    banks = [sorted(i for i, c in colors.items() if c == k) for k in range(2)]
    if len(edges) != len(banks[0]) * len(banks[1]):
        return None
    for left, right in (banks, banks[::-1]):
        if len(left) != r:
            continue
        matrices = [tuple(edges[tuple(sorted((x,y)))] for x in left) for y in right]
        normal = inverse(matrices[0])
        if normal is None:
            continue
        normalized = [compose(normal, g) for g in matrices]
        field = recover(normalized)
        if field is None:
            continue
        dirs = [g[0] for g in normalized]
        span = Span()
        if not all(span.add(h) for h in dirs):
            continue
        value = solve_field(field, dirs, [apply(normal, linear[i]) for i in left],
                            [apply(normal, linear[i]) for i in right], apply(normal, const), codimension)
        if value is not None:
            return value
    return None
