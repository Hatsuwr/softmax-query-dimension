"""Numerical sphere sections and exact full-spark checks. Python 3.10+, numpy."""
from itertools import combinations
from fractions import Fraction as F
from math import prod
import numpy as np
rng=np.random.default_rng(100932)
def t(n,a,j):
    u=a/np.sqrt(j)
    return np.sinh(u)/(n-j+j*np.cosh(u))
def section(x,n,a):
    j=x.shape[1]
    u=np.zeros(len(x))
    v=np.full(len(x),n*np.cosh(a))
    for _ in range(105):
        L=(u+v)*.5
        z=np.arcsinh(L[:,None]*x)
        rest=a*a-(z*z).sum(1)
        den=np.cosh(z).sum(1)+np.cosh(np.sqrt(np.maximum(rest,0)))+n-j-1
        pred=(L<den)&(rest>=0)
        u=np.where(pred,L,u);v=np.where(pred,v,L)
    z=np.arcsinh(u[:,None]*x)
    w=np.sqrt(np.maximum(0,a*a-(z*z).sum(1)))
    den=np.cosh(z).sum(1)+np.cosh(w)+n-j-1
    assert np.max(abs(np.sinh(z)/den[:,None]-x))<1e-9
    assert np.max(abs((z*z).sum(1)+w*w-a*a))<1e-9
cnt=0;profiles=0
for n in (3,4,5,7,11,20):
    for j in range(2,n):
        for a in (.02,.75,2.,4.,8.7,17.):
            x=rng.uniform(-1,1,(80,j));x[0]=1;x[1]=-1;x[2]=0
            x[3]=np.arange(j)%2*2-1
            section(x*t(n,a,j),n,a);cnt+=len(x)
for m in range(4,11):
    for r in range(2,m//2+1):
        for J in combinations(range(m),2*r):
            w=[F(1,prod(i-j for j in J if i!=j)) for i in J]
            assert all(sum(b*i**k for i,b in zip(J,w))==0 for k in range(2*r-1))
            c=min(map(abs,w))/max(map(abs,w))
            assert c>=F(1,(m-1)**(2*r-1))
            p=1
            while r**p<(m-1)**(2*r-1):p+=1
            assert c*r**p>=1
            profiles+=1
print('Sphere sections:',cnt,'exact Vandermonde circuits:',profiles)
for a in [.1,2.,5.,8.7,20.,100.]:
    n=12
    for r in [2,3,4]:
        v=np.linspace(0,a/np.sqrt(r+1),10001)
        u=np.sqrt((a*a-v*v)/r)
        V=(np.sinh(u)+np.sinh(v))/(4*(n-r-1+r*np.cosh(u)+np.cosh(v)))
        assert V.max()<=1/(2*(r+1))+1e-12
        assert V.max()>=t(n,a,r+1)/2-1e-12
        h=np.linspace(0,a/np.sqrt(4*r),10001)
        g=np.sqrt(a*a/(2*r)-h*h)
        Z=np.sinh(g)*np.cosh(h)/(2*(n-2*r+2*r*np.cosh(g)*np.cosh(h)))
        assert Z.max()<=V.max()+1e-9
        if a in (8.7,100.):print('n',n,'a',a,'d',2*r-1,'grid lower, two-level upper, r bound, 2r bound',*map(lambda x:round(float(x),8),[Z.max(),V.max(),t(n,a,r)/2,t(n,a,2*r)/2]))
