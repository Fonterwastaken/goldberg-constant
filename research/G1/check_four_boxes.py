"""Optional smaller arithmetic certificate for the G1 contradiction.
Regenerate the Fourier coefficients first. Four boxes suffice for the
weaker upper bound 0.96, which still beats the stationary lower bound 0.99.
The analytic enclosure proof remains external to this computation.
"""
from fractions import Fraction as Q
import check_derivative as cert
for i in range(4):
    v=cert.bound_box(-cert.E+2*cert.E*i/4,-cert.E+2*cert.E*(i+1)/4)
    assert v < Q(24,25)
    print(i,cert.roundup(v,10**6))
print('PASS: all four closed boxes; derivative bound < 24/25 < 99/100')
