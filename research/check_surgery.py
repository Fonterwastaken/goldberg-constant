"""Exact arithmetic for the quantitative same-label cuff exclusion."""
from fractions import Fraction as Q
from check_cusps import exp_bounds, sinh_hi
r0=Q(51,2000); R=Q(129,5000)
assert R-r0==Q(3,10000)
assert 1+r0 < 3420*(R-r0)
assert exp_bounds(Q(33,4))[0] > 3420
pi=Q(157,50)
assert Q(7,4)**2>3 and Q(7,2)**2>12
assert Q(7,4)+3*Q(33,4)/pi<10
assert Q(7,2)+2*Q(33,4)/pi<10
assert sinh_hi(Q(3,20))<Q(2,13)
assert exp_bounds(3*pi)[0]>10000
assert (1+Q(1,2500))/(1-Q(1,2500)) < Q(1001,1000)
assert exp_bounds(Q(6))[0]>4/R
assert exp_bounds(Q(3,500))[1]<Q(1007,1000)
assert R*Q(1007,1000)<Q(26,1000)
assert sinh_hi(Q(3,20))*sinh_hi(Q(47,20))<1
eta=Q(1,30)
assert 3*eta<Q(3,20)
assert 64/(eta*eta)==57600
assert (2*57600-1)*3*eta<11520
print('PASS: same-label cuff cutoff > 3/10, under QC surgery and prior analytic exclusion')
print('PASS: doubled core thick part and finite net constants')
