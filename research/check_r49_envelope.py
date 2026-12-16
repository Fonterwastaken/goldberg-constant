"""Exact rational checks used in the R49 theta envelope."""
from fractions import Fraction as F
from math import factorial
x = F(314,100)*F(173,100)/2
assert F(173,100)**2<3
assert sum(x**n/factorial(n) for n in range(9))>14
Q=F(1,14)
assert Q**2/(1-Q**2)==F(1,195)
assert 2*Q/(1-Q)==F(2,13)
assert 16*(F(194,195)/F(15,13))**4>8
assert 16*(F(196,195)/F(11,13))**4<32
assert (F(11,15))**4>F(1,4)
assert (F(15,11))**4<4
print("PASS: R49 exact scalar theta envelope comparisons")
