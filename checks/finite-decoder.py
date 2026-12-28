"""Exact finite decoder checks for the three-coordinate normalized sketch.

The tests use the ordered-profile constraint alone. No evaluations of
hyperbolic functions or claims about the realizability of the test signals.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# r=2. Columns are (1,x,x^2), with the node itself used as a dictionary key.
nodes = range(-2, 3)
pairs = list(combinations(nodes, 2))
t = F(1, 4)
B = max(sum(abs(x**j) for x in nodes) for j in range(3))
D = F(1)
for a, b in pairs:
    D = max(D, F(1 + max(abs(a), abs(b)), b - a))
for triple in combinations(nodes, 3):
    for a in triple:
        b, c0 = (x for x in triple if x != a)
        # Row of the Lagrange inverse from the three moments.
        D = max(D, F(1 + abs(b+c0) + abs(b*c0), abs((a-b)*(a-c0))))


def norm(x):
    return max(map(abs, x), default=F(0))


def moments(w):
    return tuple(sum((v*x**j for x, v in w.items()), F(0)) for j in range(3))


circuits = []
for four in combinations(nodes, 4):
    v = {x: F(1, prod(x-y for y in four if y != x)) for x in four}
    assert not norm(moments(v))
    circuits.append(v)
c = min(min(map(abs, v.values())) / norm(v.values()) for v in circuits)


def odd(x, p, q):
    """Piecewise linear map with positive knot (p,q)."""
    a = abs(x)
    assert a <= 1
    b = a*q/p if a <= p else q + (1-q)*(a-p)/(1-p)
    return -b if x < 0 else b


def encode(f):
    M = norm(f.values())
    if not M:
        return (F(0),)*3
    u = {i: odd(a/M, lam, c/2) for i, a in f.items()}
    z = moments(u)
    return tuple(M*a/norm(z) for a in z)


def decode(z):
    # Use the first two moments for a left inverse on each two-set.
    best = {}
    for a, b in pairs:
        w = {a: (b*z[0]-z[1])/(b-a), b: (z[1]-a*z[0])/(b-a)}
        W = norm(w.values())
        y = moments(w)
        assert y[:2] == z[:2]
        penalty = C*abs(y[2]-z[2])
        phi = {x: norm(y)*odd(u/W, c/2, lam) if W else F(0) for x, u in w.items()}
        # The second largest magnitude after deleting an active index is zero.
        missing = -min(map(abs, phi.values()))/lam
        for x in nodes:
            score = phi.get(x, missing) - penalty
            best[x] = max(best.get(x, score), score)
    return best


def test(f, noise=False):
    z = encode(f)
    g = decode(z)
    # Take both ends of the allowable interval at every absent coordinate.
    room = t - min(map(abs, f.values()))/lam if len(f) == 2 else t
    assert room >= 0
    for i in nodes:
        if i in f:
            truth = f[i] + (t if f[i] > 0 else -t)
            assert abs(g[i]-truth) <= t
        else:
            assert abs(g[i])+room <= t
    if noise:
        for delta in [(1, -1, 0), (0, 0, -1)]:
            u = F(1, 10**7)
            h = decode(tuple(a + b*u for a, b in zip(z, delta)))
            assert norm(h[i]-g[i] for i in nodes) <= Lip*u
    return z


trials = collisions = 0
for lam in [F(3, 5), F(4, 5), F(49, 50)]:
    K = max(2*lam/c, (1-lam)/(1-c/2))
    C = max(1+2*B*K*D, 2*B*D/c)
    Lip = (1+1/lam)*B*(1+2*K)*D + C*(1+B*D)
    test({}, True)
    trials += 1
    for i in nodes:
        for sign in (-1, 1):
            test({i: sign*t}, True)
            trials += 1
    for a, b in pairs:
        for x, y in product((-1, -lam, -F(1, 8), F(1, 8), lam, 1), repeat=2):
            if min(abs(x), abs(y)) <= lam:
                test({a: t*x, b: t*y}, abs(x) == lam and abs(y) == 1)
                trials += 1
    for v in circuits:
        for pair in combinations(v, 2):
            if min(v) not in pair:
                continue
            codes = []
            for sign in (-1, 1):
                w = {i: sign*x for i, x in v.items() if (i in pair) == (sign == 1)}
                f = {i: t*lam*odd(x/norm(w.values()), c/2, lam) for i, x in w.items()}
                codes.append(test(f, True))
            assert codes[0] == codes[1]
            collisions += 1
print("Finite decoder, exact threshold cases", trials, "disjoint collisions", collisions)
