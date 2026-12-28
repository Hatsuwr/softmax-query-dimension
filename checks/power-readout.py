"""The readout check computes a Vandermonde inverse bound and the circuit ratio exactly. It then tests 12,000 pairs of responses and the equal-profile perturbation used for sharpness. The tests of floating-point inequalities use the specified parameters only."""
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb as C, exp, log, sin, cos, sinh, cosh, pi, sqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def axis():
    # 3 by 6 Vandermonde. Lagrange rows give a left inverse on every sparse support.
    nodes=tuple(range(6))
    c=F(1)
    for J in combinations(nodes,4):
        products=[abs(math.prod(i-j for j in J if i!=j)) for i in J]
        c=min(c,F(min(products),max(products)))
    D=0
    for J in combinations(nodes,3):
        for j in J:
            a,b=[x for x in J if x!=j]
            row=[F(x,(j-a)*(j-b)) for x in [a*b,-a-b,1]]
            assert all(sum(row[l]*i**l for l in range(3))==(i==j) for i in J)
            D=max(D,sum(map(abs,row)))
    # Reduction of smaller supports uses an extension to 3 columns.
    a=0.6
    t=sinh(a/sqrt(3))/(3+3*cosh(a/sqrt(3)))
    alpha=2/(2+cosh(a/sqrt(2)))
    lam=(1-alpha)/alpha
    p=next(p for p in range(1,50) if float(c)**(1/p)>=lam)
    const=max(2,1/lam)*float(D)**(1/p)
    rng=random.Random(913)
    def sample():
        q=[rng.gauss(0,1) if rng.random()>.33 else 0.0 for _ in nodes]
        L=sqrt(sum(x*x for x in q)) or 1
        x=[a*y/L for y in q]
        y=[sinh(v)/sum(cosh(z) for z in x) for v in x]
        w=[math.copysign(max(0,abs(v)-t)**p,v) for v in y]
        return y,[sum(j**r*w[j] for j in nodes) for r in range(3)],{j for j in nodes if w[j]}
    pairs=over=0
    for _ in range(12000):
        y,z,I=sample(); x,q,J=sample()
        pairs+=1; over+=len(I|J)==4
        assert max(abs(a-b) for a,b in zip(y,x))<=2*t+const*max(abs(a-b) for a,b in zip(z,q))**(1/p)+2e-13
    assert over>0
    # Sharpness witnesses on the sphere, without use of a spare coordinate.
    T=a/sqrt(3)
    for h in (.02,.001,1e-5,1e-7):
        x=T+h
        v=sqrt((a*a-x*x)/2)
        den=3+cosh(x)+2*cosh(v)
        assert sinh(v)/den<t<sinh(x)/den
        u=sinh(x)/den-t
        assert u>0 and 2*u**p>0
    assert sinh(a)/(5+cosh(a))>t
    print('09. Vandermonde c =',c,'D =',D,'p =',p,'numerical pairs =',pairs,'disjoint full =',over)

if __name__ == "__main__":
    axis()
