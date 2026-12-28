"""Exact checks for the 24-key example. Only the standard library is needed."""
from fractions import Fraction as F
from math import factorial,comb
from itertools import product
assert __debug__
def lower(x):
    return sum(F(x**i,factorial(i)) for i in range(10))
assert lower(5)>120 and lower(2)>7
a=F(87,10)
assert 25+49<=a*a and 12*F(5,2)**2<=a*a
# For X=e^5, y=(X-1/X)/(22+X+1/X), increasing for X>=1.
lo=(120-F(1,120))/(22+120+F(1,120))
assert lo>F(4,5)
# An absent active axis, an absent inactive, or all axes seen exactly once.
costs=[lo/2,(lo-F(1,7))/4,(lo-F(1,12))/4]
assert min(costs)>F(3,20)
n=12
for signs in product((-1,1),repeat=n):
    p=[5*signs[0]]+[0]*(n-1)
    q=[x-F(5,2)*s for x,s in zip(p,signs)]
    assert sum(x*x for x in q)<=a*a
    assert set(s*(x-y) for s,x,y in zip(signs,p,q))=={F(5,2)}
    assert {abs(x) for x in q}=={F(5,2)}
# Count all subsets by budget and by which types of axes have no key.
dist={(0,False,False):1}
for j in range(n):
    nxt={}
    for (p,b,c),v in dist.items():
        for k in (0,1,2):
            key=p+k,b or (k==0 and j<7),c or (k==0 and j>=7)
            nxt[key]=nxt.get(key,0)+comb(2,k)*v
    dist=nxt
assert sum(dist.values())==2**24
for p in range(13):
    assert sum(v for (k,b,c),v in dist.items() if k==p)==comb(24,p)
    assert dist.get((p,False,False),0)==4096*(p==12)
# 13 chosen keys have full difference rank by direct inversion.
for j in range(n):
    z=[int(i==j) for i in range(n)]
    differences=[u-z[0] for u in z]+[-2*z[0]]
    assert [d-F(differences[-1],2) for d in differences[:-1]]==z
# Bound H on [0,8.7] by interval monotonicity of the two factors.
from math import isqrt
from functools import lru_cache
@lru_cache(None)
def exponential(x):
    assert 0<=x<=9
    p=s=F(1)
    for i in range(1,37):
        p*=x/i
        s+=p
    return s,s+p*x/37/(1-x/38)
def factor(x,upper):
    # sinh(x)/(11+cosh(x)) increases with x.
    t=exponential(x)[int(upper)]
    return (t*t-1)/(t*t+22*t+1)
def cos(x,upper):
    t=exponential(x)[int(upper)]
    return (t+1/t)/2
def box(l,r,b,d,upper):
    x=cos(l if upper else r,not upper)
    y=cos(d if upper else b,upper)
    return factor(r if upper else l,upper)*(y-1)/(4*(10+x+y))
def root(t):
    j=isqrt((t*10**12).numerator//(t*10**12).denominator)
    assert F(j*j,10**12)<=t<F((j+1)**2,10**12)
    return F(j,10**6),F(j+1,10**6)
u=F(484,100)
b,d=root(a*a-u*u)
assert box(u,u,b,d,False)>F(192,1000)
bins=1024
for j in range(bins):
    l=a*j/bins
    r=a*(j+1)/bins
    _,d=root(a*a-l*l)
    assert box(l,r,0,d,True)<F(194,1000)
# all-singleton shift by 5/2. At the second point y_1 < 1/12.
assert (factor(F(5),False)-F(1,12))/4>F(196,1000)
print('Exact brackets 0.192 < H < 0.194 < 0.196 < C_12:',bins,'boxes')
print('24 signed keys. Subsets through 12:',sum(comb(24,p) for p in range(13)))
print('4096 sign choices, gap bounds',*costs,'and inverse with 13 keys verified.')

# Illustrate the two later asymptotic formulas without exponential overflow.
# This evaluates explicit feasible radii at the limiting optimizer. It is
# a consistency check of the expansion, not an optimization certificate.
from math import log,cosh,sinh,sqrt,acosh,hypot,atanh
for x in (0.25,0.5,1.0,2.0):
    y=2*x*(1+x)
    t=x*x/(2*(1+x)*(1+2*x))
    for j in (40,80,160,320):
        n=2**j
        l=log(n)
        u=log(2*n*x)
        den=n-1+cosh(u)
        v=acosh(1+den*(4*t)/(sinh(u)/den-4*t))
        value=sinh(u)/den*(cosh(v)-1)/(den+cosh(v)-1)/4
        assert abs(value-t)<1e-13
        est=sqrt(2)*l+log(4*x*y)/sqrt(2)+log(x/y)**2/(4*sqrt(2)*l)
        assert abs(hypot(u,v)-est)<5/l**2
        R=2*l
        B=2*cosh(R)/(n-2+2*cosh(R))
        left=sqrt(n)*atanh(4*t)
        right=hypot(sqrt(2)*R,sqrt(n)*atanh(4*t/B))
        assert left<=right and right-left<=100*l*l/sqrt(n)
print('Two scale formulas: 16 floating-point witness comparisons.')
