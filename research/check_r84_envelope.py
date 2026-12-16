"""Independent exact rational cross-check of the R84 continuous-line budgets.
Not a substitute for kernel acceptance of the analytic statements.
Uses 3.14 < pi < 22/7 and monotonicity on [0,pi/2].
"""
from fractions import Fraction as F
from math import factorial


def exp_lower(x):
    assert x >= 0
    return sum((x**j / factorial(j) for j in range(10)), F(0))


def cos_lower(x):
    return 1 - x*x/2 + x**4/24 - x**6/720


def sin_upper(x):
    return x - x**3/6 + x**5/120 - x**7/5040 + x**9/362880


assert exp_lower(F(5)) > 128
for tag, k, root, rootlo, roothi, Y, ell, K, c, s, lo, hi, C, M, q0, qa in [
    ('21', 3, 8, F(28284,10000), F(28285,10000), F(2,5), F(71,20), 6, F(14,100), F(99,100), F(1,200), 200, 700, 1500, F(83,1000), F(113,1000)),
    ('32', 5, 24, F(48989,10000), F(48990,10000), F(1,4), F(23,5), 10, F(4,10), F(92,100), F(1,50), 50, 300, 640, F(21,100), F(29,100)),
]:
    assert 0 < rootlo and rootlo**2 < root < roothi**2
    assert k + roothi < K
    assert exp_lower(ell/2) > k + roothi
    theta = ell*Y
    assert 0 < theta < F(314,200)
    assert cos_lower(theta) > c
    assert sin_upper(theta) < s
    assert 2*c/(K+1+2*s) > lo
    assert 4/(2-2*s) <= hi
    assert F(22,7)*max(hi,1/lo) + 5 < C
    assert q0*exp_lower(2*F(314,100)*Y) > 1
    assert qa*exp_lower(2*F(314,100)*(Y-F(1,20))) > 1
    assert 2*C <= M*(1-q0*q0)
    print(f'PASS profile {tag}: root, strip, trigonometric, height, log and alias budgets')
