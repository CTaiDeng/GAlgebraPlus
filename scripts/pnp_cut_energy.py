"""Exact quadratic zero energies of a raw width-three CNF and its affine integer box."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import gcd


@dataclass
class Quadratic:
    constant: int
    linear: list
    pairs: dict

    @classmethod
    def empty(cls, size):
        return cls(0, [0] * size, {})

    def pair(self, i, j, value):
        if i == j:
            self.linear[i] += value
            return
        key = (i, j) if i < j else (j, i)
        self.pairs[key] = self.pairs.get(key, 0) + value

    def normalize(self):
        self.pairs = {key: value for key, value in self.pairs.items() if value}
        scale = gcd(self.constant, *self.linear, *self.pairs.values())
        if scale > 1:
            self.constant //= scale
            self.linear = [a // scale for a in self.linear]
            self.pairs = {key: v // scale for key, v in self.pairs.items()}
        return self

    def value(self, word):
        return (self.constant + sum(a * x for a, x in zip(self.linear, word))
                + sum(v * word[i] * word[j] for (i, j), v in self.pairs.items()))


def clause_energy(raw):
    """A private bit minimizes each nonzero cubic coefficient after equal supports are combined."""
    raw = tuple(map(tuple, raw))
    names = sorted({abs(v) for row in raw for v in row})
    index = {v: j for j, v in enumerate(names)}
    poly = defaultdict(int)
    for row in raw:
        if len(row) > 3 or 0 in row:
            raise ValueError("expected nonzero literals and width at most three")
        literals = sorted(set(row), key=abs)
        if any(-v in literals for v in literals):
            continue
        terms = {(): 1}
        for v in literals:
            expanded = {}
            for monomial, value in terms.items():
                if v > 0:
                    expanded[monomial] = value
                expanded[monomial + (index[abs(v)],)] = -value if v > 0 else value
            terms = expanded
        for monomial, value in terms.items():
            poly[monomial] += value
    energy = Quadratic.empty(len(names))
    for monomial, value in sorted(poly.items()):
        if not value:
            continue
        if not monomial:
            energy.constant += value
        elif len(monomial) == 1:
            energy.linear[monomial[0]] += value
        elif len(monomial) == 2:
            energy.pair(*monomial, value)
        else:
            private = len(energy.linear)
            weight = abs(value)
            energy.linear.append(weight if value > 0 else 2 * weight)
            for i in monomial:
                energy.pair(i, private, -weight)
            if value > 0:
                for i, j in combinations(monomial, 2):
                    energy.pair(i, j, weight)
    return names, energy


@dataclass
class IntegerChart:
    energy: Quadratic
    forms: list
    axes: list

    def lift(self, word):
        result = []
        for offset, coeff, den in self.forms:
            value = offset + sum(a * word[i] for i, a in coeff.items())
            if value not in (0, den):
                raise ArithmeticError("zero energy failed the integer box")
            result.append(int(value == den))
        return tuple(result)


def box_energy(n, rows):
    """Free physical bits, triangular excess for integral rows, exact binary ports for fractional rows."""
    from pnp_lattice_fibres import affine_chart, integral_form

    chart = affine_chart(n, rows)
    if chart is None:
        return None
    axes, raw_forms = chart
    forms = [integral_form(offset, coeff) for offset, coeff in raw_forms]
    energy = Quadratic.empty(len(axes))
    for offset, coeff, den in forms:
        terms = dict(coeff)
        if den == 1:
            energy.constant += offset * (offset - 1) // 2
            for i, a in terms.items():
                energy.linear[i] += offset * a + a * (a - 1) // 2
            factor = 1
        else:
            terms[len(energy.linear)] = -den
            energy.linear.append(0)
            energy.constant += offset * offset
            for i, a in terms.items():
                energy.linear[i] += 2 * offset * a + a * a
            factor = 2
        for (i, a), (j, b) in combinations(terms.items(), 2):
            energy.pair(i, j, factor * a * b)
    return IntegerChart(energy, forms, axes)
