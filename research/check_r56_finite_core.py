"""Exact rational scalar check for the R17 finite-core route.
No hyperbolic geometry is checked by this program."""
from fractions import Fraction as Q
from math import factorial
def exp_upper(x, n=24):
    assert 0 <= x < n+2
    return sum((x**j/factorial(j) for j in range(n+1)), Q(0)) + x**(n+1)/factorial(n+1)/(1-x/(n+2))
r=Q(51,2000)
assert exp_upper(Q(229,100)) < Q(989,100)
assert Q(489,100)**2 < 24
assert exp_upper(Q(183,50)) < Q(2000,51)
assert exp_upper(Q(17,25)) < Q(199,100)
assert r*r < 1-Q(99,100)**2
P=Q(22,7); L=Q(229,50)
b=L/(6*P)
cap=2*P/L*(P-b+b**3/3)
assert cap == Q(17537209302589,4399080840000)
assert cap < 4
assert Q(183,50)+Q(1,2)*Q(17,25) == 4
print("PASS: scalar upper bound",cap,"< 4; lower bound > 4")
