"""Exact rational bounds for the trace-14 slit exclusion (R28).
Classical analytic input: BE, proof of Theorem 1.3, slit modulus.
"""
from fractions import Fraction as Q
from math import factorial
r = Q(51, 2000)
def exp_upper(x, n=24):
    assert 0 <= x < n+2
    return (sum((x**j/factorial(j) for j in range(n+1)), Q(0))
            + x**(n+1)/factorial(n+1)/(1-x/Q(n+2)))
assert exp_upper(Q(183,50)) < 1/r
assert exp_upper(Q(17,25)) < Q(199,100)
assert exp_upper(Q(13,5)) < Q(139,10)
assert r**4 < 1-Q(99,100)**2
assert Q(69,10)**2 < 48
lower=Q(183,50)+Q(2,7)*Q(17,25)
upper=Q(22,7)**2/Q(13,5)
assert lower == Q(1349,350)
assert upper == Q(2420,637)
assert lower > upper
print("PASS: slit trace-14 contradiction; exact lower =",lower,
      "upper =",upper,"gap =",lower-upper)
