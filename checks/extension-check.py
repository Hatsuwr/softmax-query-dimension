"""Finite examples for the bounds in the paper. Run with Python 3, NumPy and assertions enabled.
These examples do not establish a global optimum.
"""
from fractions import Fraction as F
from math import sqrt, sinh, cosh, asin, acos, pi
import numpy as np

assert __debug__
rng=np.random.default_rng(261226)
def nine():
    count=0
    for m in [2,3,4,5,8,16,64,128,256]:
        r=1/sqrt(m)
        for b in (0,1,60):
            q0=np.r_[np.full(m,r),np.zeros(b)]
            q=rng.normal(size=(512,m+b))
            q/=np.linalg.norm(q,axis=1)[:,None]
            q[256:]*=rng.random((256,1))
            q=np.vstack([q,q0+q[:24]*np.geomspace(1e-7,0.3,24)[:,None],q0,-q0,
                         np.eye(1,m+b),np.zeros((1,m+b))])
            q/=np.maximum(1,np.linalg.norm(q,axis=1))[:,None]
            for a in [sqrt(r/2)*s for s in (.2,.9,1)]:
                assert a/r*sinh(a)*(1+cosh(a)/(m+b))<=cosh(a*r)
                ds=2*(b+m*cosh(a*r))
                target=sinh(a*r)/ds
                D=2*np.cosh(a*q).sum(axis=1)
                act=q[:,:m]
                delta=np.sinh(a*act)/D[:,None]-a*cosh(a*r)/ds*(act-act.mean(axis=1)[:,None])
                assert abs(np.max(abs(delta))-target)<2.e-14
                count+=len(q)
    print("9  Formula and attaining examples checked on",count,"query/scale combinations.")

if __name__=='__main__':
    nine()
    ar=2.0
    assert ar*cosh(ar)>2*sinh(ar)
    print("9  The outside-scale example exceeds the proposed error at ar = 2.")
