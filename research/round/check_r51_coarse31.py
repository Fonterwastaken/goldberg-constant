"""R51: independent coarse scalar replay from R50's interval outputs."""
from fractions import Fraction as Q
import check_r50_small31 as s
pos=[726,178,15,3,1,1,1,1]
neg=[2313,310,31,5,1,1,1,1]
assert s.A[0][1] <= -Q(17,10)
for j in range(1,9):
    assert s.ab(j)<=Q(pos[j-1],1000)
    assert s.ab(-j)<=Q(neg[j-1],1000)
assert s.exp(s.U).hi()<Q(13,10)
W=sum(Q(pos[j-1]+neg[j-1],1000)*s.sig**j*(Q(13,10)**j-1) for j in range(1,9))+2*s.M*s.b**9/(1-s.b)
P=sum(Q(pos[j-1],1000)*s.sig**j*s.R**j for j in range(1,9))+s.M*s.b**9/(1-s.b)
assert W<Q(14,5) and P<Q(17,50)
cap=-Q(17,10)+6*Q(22,7)*s.E+Q(14,5)+Q(17,50)+s.R*(3*s.U+Q(14,5))+3*s.r/(1-s.r)
assert cap==Q(259636690967,85268750000)
assert cap<Q(31,10)<Q(349,100)
print("PASS: R51 coarse rational upper",cap,"< 31/10 < 349/100")
