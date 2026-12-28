import numpy as np
from fractions import Fraction as F
from math import factorial
from numpy.linalg import norm
rng=np.random.default_rng(26091226)
assert F(87,10)**2/6 > F(71,20)**2
assert sum(F(71,20)**i/factorial(i) for i in range(9))>34
assert F(1155,7620)>F(22,10)*F(6861,100000)
np.seterr(all="raise")
count=bases=pair_cases=sparse=0
for m in [2,3,4,5,6,7,8,11,16,21,32]:
 for b in [0,1,5,60]:
  for a in [.01,.5,2.,5.,8.7,15.,32.]:
   n=m+b
   N=160
   z=rng.normal(size=(N,n))
   z*=a*(rng.random(N)**(1/n)/norm(z,axis=1))[:,None]
   y=np.sinh(z[:,:m])/np.cosh(z).sum(axis=1,keepdims=True)
   tgrid=np.linspace(0,a/2,4097)
   sgrid=np.sqrt(a*a/2-tgrid*tgrid)
   grid=np.sinh(sgrid)*np.cosh(tgrid)/(2*(n-2+2*np.cosh(sgrid)*np.cosh(tgrid)))
   # Attainable value at sampled angles, with a small slack for the auxiliary scan.
   up=grid.max()
   assert max(np.ptp(y,axis=1))<=4*up+1e-6
   t=(z[:,:m]-np.roll(z[:,:m],1,axis=1))*.5
   s=np.sqrt(a*a/2-t*t)
   g=lambda x: np.sinh(x+t)/(n-2+2*np.cosh(x)*np.cosh(t))
   Z=np.sinh(a)/(n-1+np.cosh(a))
   lo=np.where(abs(t)<=s,g(-s),np.minimum(0,np.sign(t)*Z))
   hi=np.where(abs(t)<=s,g(s),np.maximum(0,np.sign(t)*Z))
   assert (lo<=y+1e-12).all() and (hi>=y-1e-12).all()
   assert np.max(hi-lo)<=4*up+1e-6
   count+=m*N
   for d in range(m):
    j=d//2
    threshold=np.sort(np.abs(y),axis=1)[:,-j-1]
    x=a/np.sqrt(j+1)
    assert (threshold<=np.sinh(x)/(n-j-1+(j+1)*np.cosh(x))+1e-12).all()
    sparse+=N
    V=np.linalg.qr(rng.normal(size=(m,m)))[0]
    A=V[:d];P=V[d:].T@V[d:];i=np.argmax(np.diag(P))
    u=P[:,i]/P[i,i]
    e=np.eye(m)[i];u=u-e
    r=min(1,np.sqrt((m-d)/d)) if d else 1
    assert norm(A@(u+e))<1e-10 and norm(r*u)<=1+1e-11
    bases+=1
    if 2*d<=m:
      assert norm(u)<=1+1e-11
      t=np.append(np.linspace(0,a/2,9),tgrid[grid.argmax()])
      s=np.sqrt(a*a/2-t*t)
      z1=(s+t)[:,None]*e+(s-t)[:,None]*u;z2=-(s-t)[:,None]*e-(s+t)[:,None]*u
      assert norm(A@(z1-z2).T)<1e-9 and np.max(norm(np.r_[z1,z2],axis=1))<=a+1e-10
      yi=lambda z:np.sinh(z[:,i])/(b+np.cosh(z).sum(axis=1))
      bound=np.sinh(s)*np.cosh(t)/(2*(n-2+2*np.cosh(s)*np.cosh(t)))
      assert ((yi(z1)-yi(z2))/4>=bound-1e-12).all()
      pair_cases+=len(s)
print('finite comparison via exact fractions passed; numerical cross-checks',count,'coordinate intervals',bases,'kernel matrices',pair_cases,'pair lower-bound cases',sparse,'threshold trials')
