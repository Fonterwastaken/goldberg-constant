"""Exact cost of substituting uniform boundary errors for Wiener norms.
Inputs are the already checked R24 integer outputs and R14D scalar
certificate cap; this script does not check the analytic premises."""
from fractions import Fraction as Q
R = Q(159688,1000000)
E = Q(473,1000)*R/(1-R)**2 + 30*R**7*(7-6*R)/(1-R)**2
assert E < Q(108,1000)
old = [789012631,567624175,512904158,624940943]
revised = [Q(x,10**9)-Q(77,1000)+E for x in old]
assert all(x < Q(82,100) for x in revised)
assert Q(82,100) < Q(99,100)
extra32 = Q(1,1000)*(R/(1-R)-R)+1000*R**13*(1/(1-R)-1)
assert extra32 < Q(31,10**6)
assert Q(3385545,10**6)+extra32 < Q(3386,1000) < Q(349,100)
print("PASS: revised uniform G1 scalar cap < .82 < .99")
print("PASS: revised uniform (3,2) scalar cap < 3.386 < 3.49")
print("G1 uniform error budget exact:",E)
print("G1 largest revised bound exact:",max(revised))
print("G8 additional cost exact:",extra32)
