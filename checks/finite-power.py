"""The finite-power check tests both coefficients following Theorem 18 on 84,420 ordered two-level profiles. It also checks an unequal profile outside these sufficient regimes. These floating-point evaluations test the inequalities on a grid. The proof chooses the finite power using the null-vector ratio."""
from math import sqrt, sinh, cosh, tanh

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def power():
    samples=0
    for r in [2,3,4,5,10,20]:
        for n in [2*r,4*r,100*r,10**6,10**12]:
            for a in [.001,.2,.5,1.,1.4,2.,3.,5.,8.,13.,21.,34.,55.,89.]:
                T=a/sqrt(r+1)
                t=sinh(T)/(n-r-1+(r+1)*cosh(T))
                alpha=max(r/(r+cosh(a/sqrt(r))),r*(1-(1-(r+1)*t)*tanh(a/sqrt(r)))/(r+1))
                if t>=1/(2*r) or cosh(a/sqrt(r))<r: assert alpha>.5
                for i in range(201):
                    v=T*i/200
                    u=sqrt((a*a-v*v)/r)
                    D=n-r-1+r*cosh(u)+cosh(v)
                    s,z=sinh(u)/D,sinh(v)/D
                    assert alpha*s+(1-alpha)*z<=t+5e-14
                    if alpha>.5:assert s+z<=2*t+5e-14
                    samples+=1
    r,n,a=2,10**9,18
    T=a/sqrt(3);u=a/sqrt(2)
    # An unequal profile can beat the equal profile outside the sufficient regimes.
    assert sinh(u)/(n-r+r*cosh(u))>2*sinh(T)/(n-3+3*cosh(T))
    print(samples,'floating profile tests and one counterexample to a blanket equality')

if __name__ == "__main__":
    power()
