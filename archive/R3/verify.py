"""Exact rational certificate for numerical consequences of R3.
Analytic inputs (not mechanically verified here): BE 1.2 and Dubinin slit
bound; funnel/core modulus lemma in PROOF.md; exp and arctan series.
No floating point arithmetic is used for assertions.
"""
from fractions import Fraction as Q
from math import factorial

def exp_upper(x, n=48):
    assert 0 <= x < n+2
    s = sum((x**k / factorial(k) for k in range(n+1)), Q(0))
    return s + (x**(n+1)/factorial(n+1))/(1-x/Q(n+2))

def atan_bounds(x, n=20):
    assert 0 < x < 1 and n%2==0
    s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    return s,s+x**(2*n+1)/Q(2*n+1)

# Machin identity pi=16 atan(1/5)-4 atan(1/239).
a,b=atan_bounds(Q(1,5)); c,d=atan_bounds(Q(1,239))
p0,p1=Q(31415,10000),Q(31416,10000)
assert p0<16*a-4*d and 16*b-4*c<p1

# L_k=2 acosh(k). Prove rational lower bounds using exp monotonicity.
for k,l,s in [(3,Q(35254,10000),Q(28284,10000)),
              (5,Q(45848,10000),Q(48989,10000)),
              (7,Q(5267,1000),Q(6928,1000)),
              (9,Q(5774,1000),Q(8944,1000))]:
    assert s*s<k*k-1
    assert exp_upper(l/2)<k+s

# Global baseline for total multiplicity >=4.
l5=Q(45848,10000)
assert 2*p1*p1/l5<Q(431,100)
assert exp_upper(Q(431,100))<Q(1000,13)

# For r <= .026, q>=2: sqrt(1-r^(2q))>.99.
r0=Q(26,1000)
assert 1-r0**4>Q(99,100)**2

# E = 2*pi* M(L,q). M decreasing in L, increasing in q.
# atan(x)>=x-x^3/3, and pi lies between p0 and p1.
# Use q_max to bound M, and a rational c < 1.99^(2/q_max).
rows=[(3,Q(35254,10000),Q(51123,10000),Q(158,100),Q(95,10000)),
      (4,l5,Q(39787,10000),Q(141,100),Q(26,1000)),
      (5,l5,Q(40582,10000),Q(1316,1000),Q(227,10000))]
for q,l,e,c,bound in rows:
    x=l/(2*p0*(q-1))
    E=2*p1*p1/l-Q(1,q-1)*(1-x*x/3)
    assert E<e
    assert c**q<Q(199,100)**2
    assert bound*exp_upper(e)<c
    print(f'PASS: q <= {q}, length >= {l}: r > {bound} (if r <= 0.026)')

# R1 elimination of total multiplicity >=6 except 7, and N=7 or (4,1).
assert 2*p1*p1/Q(5774,1000)<Q(342,100)
assert exp_upper(Q(342,100))<Q(1000,26)
assert 2*p1*p1/Q(5267,1000)<Q(375,100)
assert exp_upper(Q(375,100))<Q(500,11)
assert Q(6,5)**7<Q(199,100)**2
assert Q(6,5)*Q(11,500)>r0
print('PASS: all rational certificates')
