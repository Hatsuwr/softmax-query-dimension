"""Example 15. Check the six-bit message bound and exercise the decoder."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from decimal import Decimal, localcontext


def proof_bounds():
    a = Q(87, 10)
    # Every retained key has at most one opposite. The other differences
    # are at most a sqrt(2) < 2a - 5 on the unit ball.
    assert 2*a > 5 and (2*a-5)**2 > 2*a*a
    assert sum(Q(5**i, factorial(i)) for i in range(9)) > 120
    # Divide the reciprocal probability bound by exp(2a).
    assert 1+Q(1+11, 120) < 1+(18-2*a)
    grid = [Q(2*j, 7) for j in range(64)]
    assert (grid[0], grid[-1]) == (0, 18)
    h = max(y-x for x, y in zip(grid, grid[1:]))/2
    # The signed errors are linear in the 13 log rounding errors.
    # Check the entire cube by its vertices. This also handles the
    # shared first coordinate and both choices at each rounding tie.
    largest = Q(0)
    for errors in product((-h, h), repeat=13):
        shift = (errors[0]+errors[-1])/2
        radius = max(abs(shift-e) for e in errors[:-1])
        largest = max(largest, 2*radius)
    assert largest == Q(4, 7)
    assert largest/4 < Q(15, 100)  # use tanh(t) <= t
    print('13 observations, 64 levels, 78 bits')
    print('8192 error vertices, maximum signed logit range', largest)
    print('coordinate error at most', largest/4)


def call(z):
    pos = [x.exp() for x in z]
    neg = [(-x).exp() for x in z]
    normalizer = sum(pos)+sum(neg)
    return [(1+(pos[i]-neg[i])/normalizer)/2 for i in range(7)]


def encode(z):
    w = [x.exp() for x in z]+[(-z[0]).exp()]
    mass = sum(w)
    return [round(-(v/mass).ln()*7/2) for v in w]


def decode(message):
    assert len(message) == 13 and all(0 <= i < 64 for i in message)
    return call([Decimal(message[0]+message[-1]-2*i)/7 for i in message[:-1]])


def examples():
    # Decimal examples exercise the formulas. The rational bound above
    # applies to exact pre-rounding probabilities on the full query ball.
    cases = [[0]*12]
    for i in range(12):
        for sign in (-1, 1):
            z = [0]*12
            z[i] = sign*Decimal('8.7')
            cases.append(z)
    for i in range(1, 12):
        for sign in (-1, 1):
            z = [5]+[0]*11
            z[i] = sign*7
            cases.append(z)
    cases += [[Decimal('2.5')]+[Decimal('-2.5')]*11]
    with localcontext() as ctx:
        ctx.prec = 60
        for case in cases:
            z = list(map(Decimal, case))
            assert sum(x*x for x in z) <= Decimal('8.7')**2
            result = decode(encode(z))
            assert max(abs(x-y) for x, y in zip(result, call(z))) < Decimal('0.15')
    print(len(cases), 'numerical encoder and decoder examples passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    proof_bounds()
    examples()
