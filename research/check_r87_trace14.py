"""Exact rational scalar replay for the published BE Theorem 1.3.
This is NOT a formalization of the geometric theorem itself.
"""
from fractions import Fraction as Q
from math import factorial

def exp_lower(x,n=16):
    return sum((x**k/factorial(k) for k in range(n+1)),Q(0))

def exp_upper(x,n=16):
    assert 0<=x<n+2
    return exp_lower(x,n)+x**(n+1)/factorial(n+1)/(1-x/(n+2))

# 13/5 < log(7+sqrt(48)) < 3
assert Q(69,10)**2<48<7**2
assert exp_upper(Q(13,5))<7+Q(69,10)
assert exp_lower(Q(3))>14
# With 3<pi<22/7, 3 < pi^2/log(7+sqrt(48)) < 19/5.
assert 3**2/Q(3)==3
assert Q(22,7)**2/Q(13,5)<Q(19,5)
# Consequently 11/500 < exp(-pi^2/log(7+sqrt(48))) < 1/4.
assert exp_upper(Q(19,20))<Q(259,100)
assert Q(259,100)**4<Q(500,11)
assert exp_lower(Q(3))>4
# For 2<=q<=7, 1+sqrt(1-16*a^(2q)) > 7/4.
# (7/6)^q <= (7/6)^7 < (7/4)^2.
assert 1-16*Q(1,4)**4>Q(3,4)**2
assert Q(7,6)**7<Q(7,4)**2
assert Q(11,500)*Q(7,6)>Q(51,2000)
print("PASS: BE trace-14 lower bound > 77/3000 > 51/2000 for 2<=q<=7")
