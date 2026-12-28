"""Exact small LP vertex tests, including the two disjoint representations of the same code.
Run with Python 3.10+ and assertions. Only integer data and fractions are used.
"""
from itertools import combinations, product
from math import comb
from fractions import Fraction as F

def det(a):
    n=len(a)
    if n==1:return a[0][0]
    if n==2:return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    x,y,z=a
    assert n==3
    return x[0]*(y[1]*z[2]-y[2]*z[1])+x[1]*(y[2]*z[0]-y[0]*z[2])+x[2]*(y[0]*z[1]-y[1]*z[0])

def moments(w,n):
    return [sum(a*i**h for i,a in enumerate(w,1)) for h in range(n)]

count=0
def solve(z,m,k,j):
    # Eliminate constant term using p(j)=1. Last variable is the residual radius.
    global count
    count+=2
    D=(m+1)**(k-1)
    b=[z[i] for i in range(k+1)]
    rows=[[z[i+l]-j**l*z[i] for l in range(1,k)] for i in range(k+1)]
    eq=[]
    for i in range(k):
        a=[-j**l for l in range(1,k)] if i==0 else [int(i==l) for l in range(1,k)]
        for sign in (-1,1):
            eq.append(([sign*x for x in a]+[0],D-sign*int(i==0)))
    for i in range(k):
        a=[u-j*v for u,v in zip(rows[i+1],rows[i])]
        for sign in (-1,1):
            eq.append(([sign*x for x in a]+[-1],-sign*(b[i+1]-j*b[i])))
    scores=[F(0),F(0)]
    for fs in combinations(eq,k):
        A,rhs=zip(*fs)
        den=det(A)
        if not den:continue
        v=[det([row[:t]+[y]+row[t+1:] for row,y in fs]) for t in range(k)]
        if den<0:den=-den;v=[-x for x in v]
        if any(sum(u*x for u,x in zip(a,v))>y*den for a,y in eq):continue
        H0=den*b[0]+sum(u*x for u,x in zip(rows[0],v))
        for s,sgn in enumerate((1,-1)):
            scores[s]=max(scores[s],F(sgn*H0-k*D*v[-1],den))
    return scores[0]-scores[1]

def thin(v,r):
    t=sorted(map(abs,v),reverse=True)[r]
    return tuple(max(0,x-t)-max(0,-x-t) for x in v)

def candidate(z,m,r,a):
    diff=[y-a*x for x,y in zip(z,z[1:])]
    v=[F(solve(diff,m,r-1,j),j-a) if j!=a else F(0) for j in range(1,m+1)]
    v[a-1]=z[0]-sum(v)
    return thin(v,r)

assert __debug__
tests=0
for k,m in [(1,4),(2,5),(3,5)]:
    for w in product((-1,0,1),repeat=m):
        if sum(x!=0 for x in w)>k:continue
        z=moments(w,2*k)
        assert tuple(solve(z,m,k,j) for j in range(1,m+1))==w
        tests+=1
print("Signed sparse vectors",tests)
col=0
for r in (2,3,4):
    m=2*r
    ker=[(-1)**i*comb(m-1,i) for i in range(m)]
    assert not any(moments(ker,m-1))
    sets=[s for s in combinations(range(m),r) if 0 in s]
    if r==4:sets=sets[::7]
    for S in sets:
        u=tuple(x if i in S else 0 for i,x in enumerate(ker))
        v=tuple(-x if i not in S else 0 for i,x in enumerate(ker))
        z=moments(u,m-1)
        assert z==moments(v,m-1)
        C={candidate(z,m,r,a) for a in range(1,m+1)}
        assert C=={u,v}
        col+=1
print("Disjoint support collisions",col)
for x,r in [((1,0,-2,0,0,0),3),((0,9,0,0),2),((0,0,0,0),2)]:
    assert x in {candidate(moments(x,2*r-1),len(x),r,a) for a in range(1,len(x)+1)}
print("Short supports",3)

# A wrong guess can survive thresholding. It must still be penalized.
u=(1,0,10,0,5,0,0);v=(0,5,0,10,0,1,0)
z=moments(u,5)
assert moments(v,5)==z
out=[candidate(z,7,3,j) for j in range(1,8)]
assert set(out[:6])=={u,v} and moments(out[6],5)!=z
assert all(sum(x!=0 for x in c)<=3 for c in out)
print("Collision with an extra node",len(set(out)),"distinct candidates, including a spurious one")
from random import Random
rng=Random(97013)
perturbations=0
for k,m in [(1,4),(2,5),(3,6)]:
    D=(m+1)**(k-1)
    L=2*k*D*(1+(m+1)*k*D)
    for _ in range(12):
        z=[rng.randint(-4,4) for _ in range(2*k)]
        e=[F(rng.randint(-4,4),4096) for _ in z]
        t=[a+b for a,b in zip(z,e)]
        j=rng.randint(1,m)
        assert abs(solve(z,m,k,j)-solve(t,m,k,j))<=L*max(map(abs,e))
        perturbations+=1
print("Inconsistent-code perturbations",perturbations,"LP optima used",count)
assert comb(64,8)==4426165368 and 2*64*63==8064

# Compare the signed Taylor cutoff on both sides of the jump with
# high-precision decimal evaluation. This is a numerical illustration,
# not a decision procedure for polynomial inequalities.
from decimal import Decimal,localcontext
def exp_cut(x,J):
    if x < -2*J:return F(0)
    acc=term=F(1)
    for j in range(1,16*J+1):
        term=term*x/j
        acc+=term
    return acc
trials=0
with localcontext() as ctx:
    ctx.prec=105
    for J in (14,32,68):
        for x in [F(0),F(-1,3),F(-2*J),-2*J-F(1,32),-2*J+F(1,32),F(-2**90)]:
            z=exp_cut(x,J)
            t=(Decimal(x.numerator)/x.denominator).exp()
            assert abs(t-Decimal(z.numerator)/z.denominator)<Decimal(2)**(-J)
            trials+=1
print("Exponential cutoff diagnostics",trials)
