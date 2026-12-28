"""Symmetric trial chords only. Stable arithmetic as n increases. No claim of global optimization."""
from math import log,atanh,sinh,exp,tanh,isclose
if not __debug__:
    raise RuntimeError("Enable assertions")
for tau in (0.01,0.125,0.24):
    b=4*tau
    c=atanh(b)
    lam=c*sinh(2*c)
    shift=log(lam/8)
    print(f'tau={tau}, predicted shift {shift:.7f}, target remainder {8*(1+shift):.7f}')
    print('  log(n)    trial shift       remainder/l       gap')
    for l in (30,100,300,1000,10000,1000000):
        R=2*l-log(l)
        def curve(u):
            # D = n(1/B-1). Evaluate scaled atanh difference before multiplying by n.
            s=R+u
            D=(1-2*exp(-l))*l*exp(-u)/(1+exp(-2*s))
            a=D*exp(-l)
            z=b*D/(1-b*b*(1+a))
            x=z*exp(-l)
            delta=z*(atanh(x)/x if x else 1.)
            return (4*R*u+2*u*u+delta*(2*c+delta*exp(-l)))/l
        left,right=shift-4,shift+4
        for i in range(100):
            a=(left*2+right)/3
            z=(left+right*2)/3
            if curve(a)<curve(z):right=z
            else:left=a
        u=(left+right)/2
        gap=curve(u)-8*(1+shift)
        print(f'{l:9d}  {u:14.7f}   {curve(u):15.7f}  {gap:+.7f}')
        if l==30:
            n=exp(l)
            s=R+u
            B=(exp(s)+exp(-s))/(n-2+exp(s)+exp(-s))
            assert isclose(B*tanh(atanh(b/B)),b,abs_tol=1e-15)
        if l>=1000000:
            assert abs(u-shift)<0.0001 and abs(gap)<0.001
