"""Fresh exact rational checks for the R7 review note.
The geometric lemmas are mathematical inputs, NOT machine-certified here.
No imports of R1-R6 verifiers, no floating-point assertions.
"""
from fractions import Fraction as F
from math import factorial

# Alternating series: enclosure of arctan on [0,1).
def atan(x, terms=64):
    assert 0 <= x < 1 and terms % 2 == 0
    low = sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(terms)), F(0))
    return low, low+x**(2*terms+1)/F(2*terms+1)

# Alternative identity pi/4 = atan(1/2)+atan(1/3).
p, P = F(3141592653589793,10**15), F(3141592653589794,10**15)
a,b=atan(F(1,2)); c,d=atan(F(1,3))
assert p < 4*(a+c) <= 4*(b+d) < P
print('PASS: pi enclosure via arctan(1/2)+arctan(1/3)')

# exp upper: scale to x/16 and apply geometric bound on the remainder,
# then square four times. Independent of previous large-argument Taylor code.
def exp_hi(x):
    assert 0 <= x <= 16
    t=x/16; n=16
    partial=sum((t**j/F(factorial(j)) for j in range(n+1)),F(0))
    upper=partial+t**(n+1)/F(factorial(n+1))/(1-t/F(n+2))
    return upper**16

# cosh via its even Taylor series, with geometric majorant on remaining terms.
def cosh_hi(x):
    assert 0 <= x <= 4
    n=20
    partial=sum((x**(2*j)/F(factorial(2*j)) for j in range(n+1)),F(0))
    first=x**(2*n+2)/F(factorial(2*n+2))
    return partial+first/(1-x*x/F((2*n+3)*(2*n+4)))

L={3:F(3525494348,10**9),5:F(4584863339,10**9),7:F(5267800000,10**9),9:F(5774500000,10**9)}
for k,l in L.items():
    assert cosh_hi(l/2)<k, (k,l)
print('PASS: lower enclosures for 2 acosh(k) via cosh Taylor series')

# E=2*pi*mod upper. y=0 gives R3; y>0 gives R4.
# Formula rewritten with atan reciprocal to keep series arguments small.
def E_hi(l,q,y=F(0)):
    x=l/(2*P*(q-1)-2*q*y)
    alo,_=atan(x)
    _,ayhi=atan(y)
    return 2*P*P/l - 2*p*alo/l + 8*P*q/l**2*(ayhi-y/(1+y*y))

cut=F(26,1000)
# For r <= cut and k >=2, lower radical; use exact kth powers.
delta=F(999999,1000000)
assert delta**2 < 1-cut**4

def bound(E,k,goal,fac):
    assert fac**k < (1+delta)**2
    assert goal*exp_hi(E)<fac, (k,goal,float(goal*exp_hi(E)),float(fac))

# q=3 and q=2, N=3: separate q=2 rather than use numerical mu.
for q,y,cap,goal,fac in [
 (3,F(1,7),F(50893,10000),F(978,100000),F(158739,100000)),
 (2,F(0),F(475,100),F(17,1000),F(19999,10000))]:
    assert E_hi(L[3],q,y)<cap,(q,float(E_hi(L[3],q,y)),float(cap))
    bound(cap,q,goal,fac)
    print(f'PASS: N=3 q={q}: r > {goal}')
# N>=4: 2 acosh(5) length lower bound, ordinary round annulus.
assert F(13,1000)*exp_hi(2*P*P/L[5])<1
print('PASS: N>=4: r > 13/1000')
# R3 finite-core reduction for 4 <= N, 2 <= q <= 4.
cap=F(399,100)
assert E_hi(L[5],4)<cap, float(E_hi(L[5],4))
bound(cap,4,F(26,1000),F(14142,10000))
print('PASS: N>=4, q<=4: r > 26/1000 (for r <= cutoff, contradiction)')
# R1 mass exclusions: N*>=9 ordinary annulus, N=7 or (4,1) slit.
assert cut*exp_hi(2*P*P/L[9])<1
# q>=2 and <=7, factor at least fac^(1) with fac^7 < (1+delta)^2
bound(2*P*P/L[7],7,cut,F(121,100))
print('PASS: N*>=9 or N=7 or (4,1) excluded at cutoff')
# Finite enumeration after proof N<=5, not a bounded stand-in for an infinite proof.
profiles={(m,n,q) for m in range(2,6) for n in range(1,m) for q in range(3,m+n+1)
          if m+n<=5 and (m,n)!=(4,1) and not (m+n>=4 and q<=4)}
assert profiles=={(2,1,3),(3,2,5)}
print('PASS: residual profiles', sorted(profiles))
print('PASS: all exact arithmetic checks; geometry and Lean not certified')
