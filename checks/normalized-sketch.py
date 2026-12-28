"""Exercises the Lipschitz bounds on thresholded inputs, including collisions with disjoint supports."""
from itertools import combinations
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(261227)

def inf(x):return np.max(np.abs(x),axis=-1)
def p9():
    cases=collisions=0
    for r,n in [(2,6),(3,8)]:
        A=np.vander(np.linspace(-1,1,n),2*r-1,increasing=True).T
        lam=.79
        circuits={}
        for ix in combinations(range(n),2*r):
            b=A[:,ix]
            v=np.array([(-1)**j*np.linalg.det(np.delete(b,j,1)) for j in range(2*r)])
            circuits[ix]=v/inf(v)
        c=min(min(abs(v)) for v in circuits.values())*.99999
        B=inf(abs(A).sum(1))
        D=max(inf(abs(np.linalg.pinv(A[:,ix])).sum(1)) for l in range(1,2*r)
              for ix in combinations(range(n),l))
        slope=(1-c/2)/(1-lam)
        const=max(1+2*B*D*2*lam/c,2*B*D/c)
        def H(x):return np.sign(x)*np.interp(abs(x),[0,lam,1],[0,c/2,1])
        def inv(x):return np.sign(x)*np.interp(abs(x),[0,c/2,1],[0,lam,1])
        def encode(f):
            m=inf(f)
            if not m:return np.zeros(len(A))
            u=A@H(f/m)
            return m*u/inf(u)
        def pair(f,b):
            nonlocal cases
            # Maximize discrepancy over all points obeying just the threshold
            # and the cross-support inequality used in the proof, t=1.
            def intervals(a):
                lo,hi=a+np.sign(a),a+np.sign(a)
                missing=a==0
                spread=1 if np.count_nonzero(a)<r else 1-min(abs(a[~missing]))/lam
                assert spread>=-1e-10
                lo[missing],hi[missing]=-spread,spread
                return lo,hi
            lo,hi=intervals(f);l2,h2=intervals(b)
            gap=inf(encode(f)-encode(b))
            assert gap<=(1+4*B*D*slope)*inf(f-b)+1e-8
            assert max(inf(hi-l2),inf(h2-lo))<=2+const*gap+1e-8
            cases+=1
        for ix,v in circuits.items():
            for side in combinations(range(2*r),r):
                I=np.array(ix)[list(side)]
                J=np.array(ix)[[j for j in range(2*r)if j not in side]]
                f=np.zeros(n);b=np.zeros(n);u=np.zeros(n);u[list(ix)]=v
                f[I]=.4*inv(u[I]/inf(u[I]))
                b[J]=.4*inv(-u[J]/inf(u[J]))
                assert inf(encode(f)-encode(b))<1e-9
                collisions+=1
                pair(f,b)
                for t in [1e-12,1e-6,.025]:
                    a=b.copy();a[J[0]]+=t
                    pair(f,a)
        for j in range(1600):
            f,b=np.zeros(n),np.zeros(n)
            for a in (f,b):
                k=rng.integers(r+1)
                a[rng.choice(n,k,replace=False)]=rng.uniform(-.7,.7,k)
            pair(f,b)
    print('09  pairs of thresholded signals',cases,'including constructed collisions',collisions,flush=True)

if __name__=='__main__':
    p9()
