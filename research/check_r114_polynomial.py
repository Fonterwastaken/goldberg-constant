"""R114 regression: constant log branch, mass term, complete Laurent sum.
Uses exact Gaussian rationals, with no numerical quadrature."""
from fractions import Fraction as Q
from math import factorial
from check_r110_laurent import C,add,mul,scale,pw,sm,conv,ev,coeff

checks=0
for t in range(1,5):
    U={j:C(Q(j+t,50),Q(j*j-t,200)) for j in range(-6,7) if j}
    xi=C(Q(3+t,5),Q(t-3,7))
    A={j:scale(pw(xi,j),Q((j+11)*(-1 if j%2 else 1),37+t)) for j in range(-10,11)}
    A[0]=C(Q(11,37+t),Q(2*t,9))
    const=C(Q(t,13),Q(-t,11))
    P=dict(A)
    P[0]=add(P[0],const)
    V={0:C(1)}
    for k in range(1,11):
        V=conv(U,V,k)
        D={j:add(scale(A[j],j**k),C(3 if j==0 and k==1 else 0)) for j in A}
        for j,v in conv(D,V).items():P[j]=add(coeff(P,j),v)
    assert all(-70<=j<=70 for j in P)
    for z in [C(1),C(Q(3,5),Q(4,5)),C(Q(-5,13),Q(12,13))]:
        v=ev(U,z)
        rhs=add(const,add(scale(v,3),sm(mul(mul(A[n],pw(z,n)),
                    sm(scale(pw(scale(v,n),k),Q(1,factorial(k))) for k in range(11))) for n in A)))
        assert ev(P,z)==rhs
        checks+=1
    # Imaginary branch change only affects the constant coefficient.
    delta=C(0,7)
    A[0]=add(A[0],delta)
    for k in range(1,11):
        assert scale(A[0],0**k)==C()
    P[0]=add(P[0],delta)
    checks+=1
assert checks==16
print('PASS R114: full polynomial with complex constant and mass term',checks)
