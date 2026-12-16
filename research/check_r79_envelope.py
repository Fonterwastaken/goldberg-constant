"""R79: exact scalar constants for continuous-line modular envelope.
Analytic derivation: R79_ACTUAL_ENVELOPE.md. Not a Lean proof.
"""
from fractions import Fraction as Q
from math import factorial

def exp_lo(x, n=20):
    assert x>=0
    return sum((x**j/factorial(j) for j in range(n+1)),Q(0))
def exp_hi(x, n=20):
    assert 0<=x<n+2
    return exp_lo(x,n)+x**(n+1)/factorial(n+1)/(1-x/(n+2))
def atan_bounds(x):
    def poly(n):return sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1)),Q(0))
    return poly(9),poly(10)
a,b=atan_bounds(Q(1,5));c,d=atan_bounds(Q(1,239));PL=16*a-4*d;PU=16*b-4*c
assert Q(314159,100000)<PL<PU<Q(22,7)
assert exp_lo(Q(71,40))>3+Q(283,100) and Q(283,100)**2>8
assert exp_lo(Q(23,10))>5+Q(49,10) and Q(49,10)**2>24
assert Q(71,50)<PL/2 and Q(23,20)<PL/2
assert exp_lo(Q(5))>128
for x,s,c in [(Q(71,50),Q(99,100),Q(14,100)),(Q(23,20),Q(92,100),Q(4,10))]:
    assert sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(5))<s
    assert sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(4))>c
for E,Y,K,s,c,B,M,q0,qa in [(Q(200),Q(2,5),6,Q(99,100),Q(14,100),700,1500,Q(82,1000),Q(113,1000)),(Q(50),Q(1,4),10,Q(92,100),Q(4,10),300,640,Q(208,1000),Q(29,100))]:
    assert 2*c/(2*K+2)>1/E and 4/(2-2*s)<=E
    assert PU*E+5<B
    assert exp_lo(2*PL*Y)>1/q0
    assert Q(2*B)/(1-q0*q0)<M
    assert q0*exp_hi(PU/10)<qa
    print('PASS: actual continuous-line envelope scalar constants',B,M,q0,qa)
