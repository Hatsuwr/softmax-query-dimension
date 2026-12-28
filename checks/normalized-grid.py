"""Supplementary checks with Python 3.12 or newer. Use assertions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, factorial as fac, cos, sin, asin, pi, sqrt, exp
from random import Random
if not __debug__: raise RuntimeError("Enable assertions.")
rng=Random(112713)

def bitcost():
    tests=0
    for m in range(4,14):
        for s in range(1,m+1):
            D=F((4*m)**(s-1),fac(s-1))
            for nodes in combinations(range(1,m+1),s):
                prod0=[]
                for j in nodes:
                    top=den=1
                    for i in nodes:
                        if i!=j:
                            top*=m+i
                            den*=abs(j-i)
                    assert top<=den*D
                    prod0.append(den)
                if s%2==0:
                    r=s//2
                    assert min(prod0)*m**(s-1)>=max(prod0)*fac(r-1)*fac(r)
                tests+=1
    print('09 cardinal and null-vector checks',tests)

def scaled_nodes():
    rng = Random(45178)
    count = 0
    for m in range(4, 15):
        nodes = [F(i, m) for i in range(1, m + 1)]
        for k in range(1, m // 2):
            cap = F((4 * m) ** (k - 1), fac(k - 1))
            for j in range(m):
                for _ in range(8):
                    support = rng.sample(range(m), k)
                    w = {i: F(rng.randrange(-12, 13), 5) for i in support}
                    z = [sum(w[i] * nodes[i] ** h for i in w) for h in range(2 * k)]
                    if j in w:
                        p = [F(1)]
                        for i in w:
                            if i == j:
                                continue
                            tmp = [F(0)] * (len(p) + 1)
                            for t, c in enumerate(p):
                                tmp[t] -= c * nodes[i] / (nodes[j] - nodes[i])
                                tmp[t + 1] += c / (nodes[j] - nodes[i])
                            p = tmp
                        assert sum(map(abs, p)) <= cap
                        assert sum(v * z[h] for h, v in enumerate(p)) == w[j]
                    trials = ([F(1)] + [F(0)] * (k - 1),
                              [F(1) - sum(nodes[j] ** h for h in range(1, k))]
                              + [F(1)] * (k - 1))
                    for p in trials:
                        assert max(map(abs, p)) <= cap
                        assert sum(v * nodes[j] ** h for h, v in enumerate(p)) == 1
                        H = [sum(v * z[h + t] for h, v in enumerate(p))
                             for t in range(k + 1)]
                        R = max(abs(H[t + 1] - nodes[j] * H[t]) for t in range(k))
                        assert abs(H[0] - w.get(j, 0)) <= m * k * cap * R
                        count += 1
    print("Scaled moment residual checks", count)

bitcost()
scaled_nodes()
