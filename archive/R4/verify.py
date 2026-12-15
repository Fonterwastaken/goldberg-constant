"""Exact rational certificate for R4 cusp-tail bound. Geometry is an input.
No floating point calculations are used in assertions.
"""
from fractions import Fraction as Q
from math import factorial

def exp_upper(x,n=48):
    assert 0<=x<n+2
    return sum((x**k/factorial(k) for k in range(n+1)),Q(0)) + x**(n+1)/factorial(n+1)/(1-x/Q(n+2))

def atan_bounds(x,n=20):
    assert 0<x<1 and n%2==0
    s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    return s,s+x**(2*n+1)/Q(2*n+1)

lo,hi=Q(314159,100000),Q(314160,100000)
a,b=atan_bounds(Q(1,5)); c,d=atan_bounds(Q(1,239))
assert lo<16*a-4*d and 16*b-4*c<hi
r0=Q(26,1000)
assert 1-r0**6>Q(9999,10000)**2
# q=3 and q=5. E = 2 pi M. Fix rational y; l is lower bound on ell.
for q,k,l,s,y,fac,goal,e in [
 (3,3,Q(352549,100000),Q(282842,100000),Q(1,7),Q(1587,1000),Q(977,100000),Q(5090,1000)),
 (5,5,Q(458486,100000),Q(489897,100000),Q(1,11),Q(1319,1000),Q(229,10000),Q(4053,1000))]:
    assert s*s<k*k-1 and exp_upper(l/2)<k+s
    T=2*q*y
    x=l/(2*hi*(q-1)-T)
    assert 0<x<1
    atlo,_=atan_bounds(x)
    _,ayhi=atan_bounds(y)
    tail=ayhi-y/(1+y*y)
    assert tail>0
    E=2*hi*hi/l-2*lo*atlo/l+8*hi*q*tail/l**2
    assert E<e, (q,float(E),float(e))
    assert fac**q<Q(19999,10000)**2
    assert goal*exp_upper(e)<fac, (q,float(goal*exp_upper(e)),float(fac))
    print(f'PASS: q={q}, ell >= 2 acosh({k}), r > {goal} if r <= 0.026')
# Example parameters for collision criterion, condition 1/40<mu is an analytic input.
r,t,R=Q(1,50),Q(9,400),Q(9,10)
assert r<t<R<1 and t/R==Q(1,40)
print('PASS: all exact arithmetic checks')
