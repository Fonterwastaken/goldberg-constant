"""R66 exact trace-18 and trace-14 exclusions at r0=51/2000.
The analytic implication from trace and slit modulus is in R66_CLASSICAL_PROOF.md.
"""
from fractions import Fraction as Q
from math import factorial
P=Q(22,7); r=Q(51,2000)
def exp_upper(x,n=24):
    assert 0<=x<n+2
    return sum((x**j/factorial(j) for j in range(n+1)),Q(0))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
assert exp_upper(Q(14,5))<17 and Q(8)**2<80
assert exp_upper(Q(263,100))<Q(348,25) and Q(173,100)**2<3
assert exp_upper(Q(183,50))<1/r
assert exp_upper(Q(17,25))<Q(199,100)
assert r*r<1-Q(99,100)**2
upper18=P*P/Q(14,5)
upper14=P*P/Q(263,100)
lower7=Q(183,50)+Q(2,7)*Q(17,25)
assert upper18==Q(1210,343)<Q(183,50)
assert upper14==Q(48400,12887)<lower7==Q(1349,350)
print("PASS: trace >=18",upper18,"< 183/50")
print("PASS: trace >=14, q<=7",upper14,"<",lower7)
