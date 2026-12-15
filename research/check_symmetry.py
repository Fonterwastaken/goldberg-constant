"""R12: exact rational certificates for the harmonic-measure lower bound.

The comparison, conformal maps and external disk threshold theorem are
analytic inputs proved/cited in R12_SYMMETRY.md, not checked by this script.
"""
from fractions import Fraction as Q
from math import factorial

def exp_hi(x,n=20):
    y=x/16
    return (sum((y**j/factorial(j) for j in range(n+1)),Q(0))+
            y**(n+1)/factorial(n+1)/(1-y/Q(n+2)))**16

assert exp_hi(Q(11,7)) < 5
assert Q(17,12)**2 > 2
assert 3-2*Q(17,12)==Q(1,6)
x=Q(1,6); R=Q(1,5); A=2*R/(1-R*R); S2=(1-x)**2/x
assert S2>4
C=2*Q(7,22)**2*(1-A*A/3)*A*(1-x*x)*2
N=1024; scale=10**14; total=0
for i in range(N):
    l=Q(2*i,N); h=Q(2*(i+1),N); v=h*h/4
    sqlo=(1-v)*(1+v/2)
    assert 0<=sqlo and sqlo*sqlo<=1-v
    z=C*l*sqlo/(((1-x)**2+x*h*h)*(S2+h*h))*Q(2,N)*scale
    total+=z.numerator//z.denominator
D=Q(total,scale)
assert D==Q(1875141828151,50000000000000)
assert D>Q(3,80)
assert Q(157,50)*Q(3,80)/4==Q(471,16000)
assert Q(471,16000)>Q(51,2000)
print('PASS: exact lower Darboux sum for d* =', D, '> 3/80')
print('PASS: t > 471/16000 > 51/2000, conditional on external analytic threshold')
print('PASS: no claim of general G1 or G8 closure')
