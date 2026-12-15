"""Exact rational certificate for R8; analytic inputs are not certified."""
from fractions import Fraction as F
from math import factorial

def atan(x, terms=64):
    assert 0 <= x < 1 and terms % 2 == 0
    low = sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(terms)), F(0))
    return low, low + x**(2*terms+1)/F(2*terms+1)

def exp_hi(x):
    assert 0 <= x <= 16
    t=x/16; n=16
    return (sum((t**j/F(factorial(j)) for j in range(n+1)),F(0)) + t**(n+1)/F(factorial(n+1))/(1-t/F(n+2)))**16

def cosh_hi(x):
    n=20
    return sum((x**(2*j)/F(factorial(2*j)) for j in range(n+1)),F(0)) + x**(2*n+2)/F(factorial(2*n+2))/(1-x*x/F((2*n+3)*(2*n+4)))

p,P=F(3141592653589793,10**15), F(3141592653589794,10**15)
a0,a1=atan(F(1,2)); b0,b1=atan(F(1,3))
assert p<4*(a0+b0)<=4*(a1+b1)<P
L=F(3525494348,10**9)
assert cosh_hi(L/2)<3
delta=F(999999,1000000); R=F(1,100)
assert delta**2 < 1-R**6
assert exp_hi(P*P/2)<150
assert (R*150)**3<(1+delta)**2
a=F(77,100); y=F(1,5); q=3
assert exp_hi(F(2))<(1+a)/(1-a)
alo,_=atan(L/(2*P*(q-1)-2*q*y))
_,tail=atan(a*y)
E_hi=2*P*P/L - 2*p*alo/L + 8*P*q/(a*L**2)*(tail-a*y/(1+a*a*y*y))
E=F(5082,1000); goal=F(197,20000); fac=F(158739,100000)
assert E_hi<E
assert fac**3<(1+delta)**2
assert exp_hi(E)<F(16115,100)
assert goal*F(16115,100)<fac
print('PASS: ell < 4 (conditional on classical annulus and slit estimates)')
print('PASS: cusp collar parameter a=77/100')
print('PASS: E<5.082; r>197/20000=0.00985 for G1')
print('PASS: arithmetic only, not geometric proof or Lean compilation')
