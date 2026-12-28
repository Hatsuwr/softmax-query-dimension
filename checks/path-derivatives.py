"""Paper 9, Lemma 12. Exact formal differentiation of Laurent polynomials.
Python standard library. This checks identities, not denominators, inequalities or
differentiability. Variables are s,d,h,u=tanh(s),v=tanh(d),C=cosh(s),D=cosh(d).
The common energy is s^2+d^2+2hsd. When it is held fixed, h varies.
"""
if not __debug__:raise RuntimeError('Enable assertions')
from collections import defaultdict
zero=(0,)*7
class P:
    def __init__(self,coeff):
        self.a={a:c for a,c in coeff.items() if c}
    def __add__(self,b):
        t=defaultdict(int,self.a)
        for a,c in cv(b).a.items():t[a]+=c
        return P(t)
    __radd__=__add__
    def __neg__(self):return P({v:-c for v,c in self.a.items()})
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        t=defaultdict(int)
        for i,c in self.a.items():
            for j,d in cv(b).a.items():t[tuple(a+b for a,b in zip(i,j))]+=c*d
        return P(t)
    __rmul__=__mul__
    def inv(self):
        (v,c),=self.a.items()
        assert abs(c)==1
        return P({tuple(-s for s in v):c})
    def __truediv__(self,b):return self*cv(b).inv()
    def __rtruediv__(self,b):return b*self.inv()
    def __pow__(self,n):
        assert n>=0
        return cv(1) if not n else self*(self**(n-1))
    def diff(self,step):
        t=cv(0)
        for v,c in self.a.items():
            for i,j in enumerate(v):
                if j:
                    w=list(v);w[i]-=1
                    t+=P({tuple(w):c*j})*step[i]
        return t
def cv(x):return x if isinstance(x,P)else P({zero:x})
s,d,h,u,v,C,D=[P({tuple(int(i==j)for i in range(7)):1})for j in range(7)]
Us=u/s;Ud=v/d
Ws=(1-Us)/u**2;Wd=(1-Ud)/v**2
ls=(1-Ws)*u;ld=(1-Wd)*v
rd=Wd/D**2
D0=C/D*(1+h*d*u**2/s);N0=D/C*(rd+Us+h*u*ld)
def step(first,energy):
    a,b=(1,0) if first else (0,1)
    z=-(a*(s+h*d)+b*(d+h*s))/(s*d) if energy else 0
    return [a,b,z,a*(1-u**2),b*(1-v**2),a*C*u,b*D*v]
ds=step(True,True);dd=step(False,True)
hs=step(True,False);hd=step(False,False)
energy=s**2+d**2+2*h*s*d
assert not energy.diff(ds).a and not energy.diff(dd).a
assert not (Us.diff(hs)+Us*ls).a
checks=[
    ('D0 / s   T,d fixed',D0.diff(ds),C/D*u**3*(Ws+h*d/s*(2*Ws-1))),
    ('D0 / d   T,s fixed',D0.diff(dd),-v*D0-C/D*(d*u**2/s**2)),
    ('N0 / s   T,d fixed',N0.diff(ds),-D/C*u*(rd+(u+ls)*(1/s+h*ld)+ld/d)),
    ('N0 / s   h,d fixed, scaled',C/D*N0.diff(hs),-u*rd-(u+ls)*Us+h*ld*(1-2*u**2)),
    ('N0 / d   h,s fixed, scaled',C*N0.diff(hd),(Wd.diff(hd)-v*Wd)/D+D*v*Us+h*u*(D*ld).diff(hd))]
for desc,a,b in checks:
    assert not (a-b).a,(desc,(a-b).a)
    print(desc,'| residual zero,',len(a.a),'nonzero terms on the left')
print('Five exact identities. Both energy derivatives vanish.')
