"""Test finite cyclic images of all integer row residuals and lift an actual Boolean word."""
from dataclasses import dataclass
from itertools import chain


def _primes(count):
    primes = []
    candidate = 2
    while len(primes)<count:
        prime = True
        for p in primes:
            if p*p>candidate:
                break
            if candidate%p==0:
                prime = False
                break
        if prime:
            primes.append(candidate)
            yield candidate
        candidate = 3 if candidate==2 else candidate+2


@dataclass(frozen=True)
class Encoding:
    base: int
    weights: tuple
    target: int
    bits: int


def encode(n,equations):
    """Signed positional encoding: no nonzero residual in the Boolean box encodes to zero."""
    height = max((abs(rhs)+sum(abs(a) for a in row.values()) for row,rhs in equations),default=0)
    base = max(2,2*height+1)
    columns = [0]*n
    target,place = 0,1
    for row,rhs in equations:
        target += place*rhs
        for i,a in row.items():
            columns[i] += place*a
        place *= base
    return Encoding(base,tuple(columns),target,max(1,(abs(target)+sum(map(abs,columns))).bit_length()))


def target_word(weights,target,modulus):
    """Exact transfer on Z/modulus with an original-coordinate predecessor for a nonempty target."""
    if modulus<1:
        raise ValueError("positive group order required")
    low = (1<<modulus)-1
    masks = [1]
    for w in weights:
        shift = w%modulus
        mask = masks[-1]
        rotated = ((mask<<shift)&low) | (mask>>(modulus-shift))
        masks.append(mask|rotated)
    key = target%modulus
    if not (masks[-1]>>key)&1:
        return None
    bits = [0]*len(weights)
    for i in reversed(range(len(weights))):
        if not ((masks[i]>>key)&1):
            bits[i] = 1
            key = (key-weights[i])%modulus
    if key:
        raise ArithmeticError("modular word did not lift to the initial group element")
    return tuple(bits)


def solve_box(n,equations,prime_count=8,filter_modulus=1):
    """Each tested group can certify absence. A positive answer must satisfy every original integer row."""
    if prime_count<0 or filter_modulus<1:
        raise ValueError("invalid number of primes or filter modulus")
    if not prime_count:
        return None,None,0
    encoding = encode(n,equations)
    moduli = chain((filter_modulus,), (filter_modulus*p for p in _primes(prime_count)))
    for m in moduli:
        word = target_word(encoding.weights,encoding.target,m)
        if word is None:
            return False,None,m
        if sum(w for w,b in zip(encoding.weights,word) if b)==encoding.target:
            if not all(sum(a*word[i] for i,a in row.items())==rhs for row,rhs in equations):
                raise ArithmeticError("positional readback disagrees with the original rows")
            return True,word,m
    return None,None,0
