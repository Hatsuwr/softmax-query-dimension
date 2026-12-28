"""Polynomial audits of the two-level comparison in Lemma 12.

Run python -I -B -S odd-identities.py. Standard library only.
The calculation works exactly in rational functions of independent
s,d,h,B,x,y, where x and y stand for exp(s), exp(d). A Laurent
monomial may use negative powers of x and y.

Only the displayed algebraic identities are checked here. Positivity,
the minimization argument and the topological step are analytic proofs.
"""
from itertools import count
from operator import add

if not __debug__:
    raise RuntimeError("Enable assertions")

zero = (0, 0, 0, 0, 0, 0)
one = {zero: 1}


def singleton(k, power=1):
    return {tuple(power * int(i == k) for i in range(6)): 1}


def plus(a, b):
    out = a.copy()
    for k, c in b.items():
        out[k] = out.get(k, 0) + c
        if not out[k]:
            del out[k]
    return out


def times(a, b):
    if a == one:
        return b
    if b == one:
        return a
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            w = tuple(map(add, u, v))
            out[w] = out.get(w, 0) + c*d
    return {k: c for k, c in out.items() if c}


def diff(a, i):
    # Partial s or d, differentiating x or y by the exponential rule.
    out = {}
    for u, c in a.items():
        if u[i]:
            w = list(u)
            w[i] -= 1
            out = plus(out, {tuple(w): u[i]*c})
        if i < 2 and u[i+4]:
            out = plus(out, {u: u[i+4]*c})
    return out


class Rational:
    def __init__(self, num, den=one):
        if isinstance(num, int):
            num = {zero: num} if num else {}
        assert den
        self.n, self.d = num, den

    def __add__(self, other):
        q = rat(other)
        if self.d == q.d:
            return Rational(plus(self.n, q.n), self.d)
        return Rational(plus(times(self.n, q.d), times(q.n, self.d)),
                        times(self.d, q.d))

    __radd__ = __add__

    def __neg__(self):
        return Rational({u: -c for u, c in self.n.items()}, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        q = rat(other)
        return Rational(times(self.n, q.n), times(self.d, q.d))

    __rmul__ = __mul__

    def __truediv__(self, other):
        q = rat(other)
        return self * Rational(q.d, q.n)

    def __rtruediv__(self, other):
        return rat(other) / self

    def __pow__(self, k):
        assert k in (2, 3)
        return self*self if k == 2 else self*self*self

    def deriv(self, i):
        return Rational(diff(self.n, i), self.d) - self*Rational(diff(self.d, i), self.d)


def rat(v):
    return v if isinstance(v, Rational) else Rational(v)


checks = count(1)


def check(label, lhs, rhs):
    delta = lhs - rhs
    assert not delta.n, (label, list(delta.n.items())[:10])
    print(next(checks), label, flush=True)


s, d, h, B, x, y = (Rational(singleton(j)) for j in range(6))
xm, ym = Rational(singleton(4, -1)), Rational(singleton(5, -1))
S, C = (x-xm)/2, (x+xm)/2
D, E = (y-ym)/2, (y+ym)/2
u, v = S/C, D/E
U, Ud = u/s, v/d
W, Wd = (1-U)/u**2, (1-Ud)/v**2
V, Vd = 1-W, 1-Wd
ls, ld = 1/s-1/(C*S), 1/d-1/(E*D)
rd = Wd/E**2
check("hyperbolic s", C**2-S**2, 1)
check("hyperbolic d", E**2-D**2, 1)
check("ell", ls, u*V)
check("r", rd, Ud-Vd)
check("U prime", U.deriv(0), -U*ls)
check("V > r sign", V-W/C**2, (S*C+u-2*s)/(s*S**2))
check("c ell derivative", (C*ls).deriv(0), C/s**2*(s*u+s**2/S**2-1))

# Set lambda=1 by homogeneity. P,Q are the actual pair logits.
P, Q = s+d, s-d
H, L = S*E+C*D, S*E-C*D
a, b = C*E+S*D, C*E-S*D
p, q = (1+h)/2, (1-h)/2
cost = B+p*a+q*b
check("energy", p*P**2+q*Q**2, s**2+d**2+2*h*s*d)
check("contrast", 2*cost/(H-L), B/(C*D)+1/v+h*u)
Anum = B*a*b+p*b+q*a
Aden = p*P*H*b+q*Q*L*a
A = Anum/Aden
# Both endpoint gradients share positive denominator a*b*Aden.
fH, fL = (H*Aden+P*Anum)*b, (L*Aden+Q*Anum)*a
Rn = d*E**2+h*s*D**2+B*C*E*(d-s*u*v)
Rd = s*C**2+h*d*S**2+B*C*E*(s-d*u*v)
check("R numerator", fH-fL, 2*a*b*Rn)
check("R denominator", fH+fL, 2*a*b*Rd)
check("R sign numerator", Rn/(d*C*E), E/C*(1+h*s*v**2/d)+B*(1-s*u*v/d))
R = Rn/Rd
deltaF = a-b+A*(P**2-Q**2)/2
check("F difference ratio", deltaF/(H-L), u+A*s*d/(C*D))
# Cancel a*b*Aden in the J quotient, using the checked R denominator.
J = ((a-b)*Aden + Anum*(P**2-Q**2)/2)/((H-L)*Rd)-1
K = (1-Ud)/(C**2*(Ud-U))
K0 = D**2/C**2
R0 = D*E/(S*C)
check("J via K", J, K+R/R0*(K0-K))
check("K ratio", K/K0, rd/(Ud-U))

N0, N1 = E/C*(rd+U+h*u*ld), Wd+U-u**2
D0, D1 = C/E*(1+h*d*u**2/s), 1-d*v*U
check("D denominator", D0+B*D1, Rd/(s*C*E))
check("J via N,D", J, d*v*(N0+B*N1)/(D0+B*D1))


# Differentiate the rational functions before imposing the energy.
Qenergy = p*P**2+q*Q**2
hs = -Qenergy.deriv(0)/Qenergy.deriv(2)
hd = -Qenergy.deriv(1)/Qenergy.deriv(2)
check("s partial at fixed T,d", 1/hs, -s*d/(s+h*d))
check("s partial at fixed T,h", -hd/hs, -(d+h*s)/(s+h*d))
check("D0 s partial at fixed T,d", D0.deriv(0)+hs*D0.deriv(2),
      C/E*u**3*(W+h*d/s*(2*W-1)))
check("D0 d partial at fixed T,s", D0.deriv(1)+hd*D0.deriv(2),
      -v*D0-C/E*d*u**2/s**2)
check("N0 s partial at fixed T,d", N0.deriv(0)+hs*N0.deriv(2),
      -E/C*u*(rd+(u+ls)*(1/s+h*ld)+ld/d))
check("N0 s partial at fixed h,d", C/E*N0.deriv(0),
      -u*rd-(u+ls)*U+h*ld*(1-2*u**2))
check("N0 d partial at fixed h,s", C*N0.deriv(1),
      (Wd.deriv(1)-v*Wd)/E + D*U+h*u*(E*ld).deriv(1))
print("All identities checked exactly.")

