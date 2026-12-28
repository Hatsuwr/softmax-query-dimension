"""Check 0.06860 < minimax error < 0.06861 for m=7, b=5 and a=87/10.
The odd profile theorem gives error 1/(4 times the minimum of the larger unnormalized
cost). The minimum is over (H,H,H,S,L,L,L) and its complement. We split
the (H,L) square into boxes and cut the S interval once in each box.
All accepted inequalities use integer arithmetic. Floating point is used
only for proposing the split and the logit and scale witnesses.

Run python -I -B -S seven.py with the standard library.
"""
from math import asinh, hypot, isqrt, sqrt
assert __debug__
D=10**12
Q=10**22
K=3
B=5
def weighted(t):
    return K*(t[0]+t[2])+t[1]
def propose(x):
    """Suggest the scale where the energy meets its budget."""
    i,j=0.0,1.0
    h,s,l=(z/D for z in x)
    for _ in range(41):
        t=(i+j)*.5
        if K*(asinh(h/t)**2+asinh(l/t)**2)+asinh(s/t)**2>75.69:
            i=t
        else:
            j=t
    v=int(j*D)
    return v, B*v+K*(hypot(x[0],v)+hypot(x[2],v))+hypot(x[1],v)
def sinh_bound(p,upper):
    """Bound Q*sinh(p/D) by rounding the positive Taylor recurrence."""
    assert 0<=p<=9*D
    t=Q
    total=0
    for j in range(1,57):
        n=D*j
        t=(p*t+(n-1 if upper else 0))//n
        if j%2:
            total+=t
    # Remaining terms from order 57 sum to less than the order-56 term
    # because successive terms have ratio at most 9/57.
    return total+t if upper else total
def certificate(x,v,upper):
    # An upper cost bound needs a scale above the energy root.
    lam=v+(60 if upper else -60)
    assert lam>0
    p=[max(0,int(D*asinh(z/lam))+(10 if upper else -10)) for z in x]
    for z,w in zip(x,p):
        if upper: assert lam*sinh_bound(w,False)>=z*Q
        else: assert lam*sinh_bound(w,True)<=z*Q
    if upper: assert 100*weighted([w*w for w in p])<=7569*D**2
    else: assert 100*weighted([w*w for w in p])>=7569*D**2
    return B*lam+weighted([isqrt(z*z+lam*lam)+int(upper) for z in x])
def excludes(x):
    # A lower bound on D times the unnormalized cost. A floating rejection
    # leaves this box open. No floating decision can certify an exclusion.
    if max(x)==0:return False
    v,g=propose(x)
    if 4*6861*g<=100000*D or v<300:return False
    return 4*6861*certificate(x,v,False)>100000*D
def suggested_middle(H,L):
    # Float heuristic. At D times the target cost, the middle coordinate
    # implied by the denominator decreases with the scale. Compare the
    # resulting total energy with the budget to suggest a middle level.
    u,v=0.0,D
    for _ in range(29):
        t=(u+v)*.5
        w=100000*D/(4*6861)-B*t-K*(hypot(H,t)+hypot(L,t))
        if w<t:
            v=t
            continue
        middle=sqrt(w*w-t*t)
        if K*(asinh(H/t)**2+asinh(L/t)**2)+asinh(middle/t)**2>75.69:
            u=t
        else:
            v=t
    return int(sqrt(max(0,w*w-t*t))) if w>t else 0
def cut(h,H,l,L):
    # On the rectangle h<=high<=H, l<=low<=L, the middle lies in [l,H].
    # Lower corners can be out of order. The symmetric gauge is defined
    # throughout the cube. Test a sufficient pair of inequalities.
    first=suggested_middle(h,l)
    if first<=l and excludes((h,l,l)):return True
    second=D-suggested_middle(D-L,D-H)
    if second>=H and excludes((D-L,D-H,D-H)):return True
    if second<=first:
        return False
    s=min(H,max(l,(first+second)//2))
    assert l<=s<=H
    # First tuple handles middle>=s, second handles middle<=s.
    return excludes((h,s,l)) and excludes((D-L,D-s,D-H))
def verify():
    x=(967596220000,D//2,32403780000)
    assert x[0]>=x[1]>=x[2] and tuple(D-t for t in x[::-1])==x
    val=certificate(x,propose(x)[0],True)
    assert 4*6860*val<100000*D
    pending=[(0,D,0,D,0)]
    checked=0
    while pending:
        h,H,l,L,depth=pending.pop()
        # Complement symmetry permits high+low >= 1.
        if l>H or H+L<D: continue
        if cut(h,H,l,L):
            checked+=1
            continue
        assert depth<25,(h,H,l,L)
        X,Y=(h+H)//2,(l+L)//2
        for i,j in ((h,X),(X,H)):
            for u,v in ((l,Y),(Y,L)):
                pending.append((i,j,u,v,depth+1))
    print('Certified 0.06860 < error < 0.06861 for m=7, b=5, a=87/10.')
    print('Boxes certified:',checked)
if __name__=='__main__':
    verify()
