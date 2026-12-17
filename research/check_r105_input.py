"""R105: simplified sufficient G8 approximation budget from live DFT endpoints.
Exact Fraction arithmetic. No assertion of analytic or kernel acceptance.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re
root=Path(__file__).resolve().parents[1]
src=(root/'research/numerics/DFT65_32.lean').read_text()
def arrays(name):
    p=src.split('def '+name+' ',1)[1].split('\ndef ',1)[0]
    return [[int(x) for x in a.split(',')] for a in re.findall(r'\[(-?\d+(?:,-?\d+)*)\]',p)][::-1]
lo,hi=arrays('lowerQ'),arrays('upperQ')
A={(1 if s==0 else -1)*n:min(Q(max(abs(lo[s][n]),abs(hi[s][n])),10**12),640*Q(208,1000)**n) for s in range(2) for n in range(1,17)}
U=Q(26,100); sig=Q(1376,1000); R=Q(159688,10**6); b=Q(38,100); E=Q(5063,100000)
def exp_lo(x):
    return sum(x**j/factorial(j) for j in range(20))
def exp_hi(x):
    assert 0<=x<21
    return exp_lo(x)+x**20/factorial(20)/(1-x/21)
def exp12(x):
    assert 0<=x<=1
    return sum(x**j/factorial(j) for j in range(12))+x**12*13/(factorial(12)*12)
for e,u,q,s,t in [(Q(15359,10**5),Q(76,100),Q(82,1000),Q(263,100),Q(47,100)),(E,U,Q(208,1000),sig,b)]:
    assert exp12(2*Q(3141593,10**6)*e)<s
    assert q*s*exp12(u)<t
W={n:a*sig**abs(n)*exp_hi(abs(n)*U) for n,a in A.items()}
EA=sum(W[n] for n in W if abs(n)>10)+1280*b**17/(1-b)
EAlo=sum(A[n]*sig**abs(n)*exp_lo(abs(n)*U) for n in W if abs(n)>10)+1280*b**17/(1-b)
weighted=sum(abs(n)*W[n] for n in W if abs(n)<=10)
utail=8*Q(22,7)*E/(1-R**4)*(R**7/(1-R)+R**21/(1-R**3))
EK=sum(A[n]*sig**abs(n)*2*(abs(n)*U)**11/factorial(11) for n in W if abs(n)<=10)
assert Q(224,100000)<EAlo<=EA<Q(2247863,10**9)
assert weighted<Q(9605,1000)
assert utail<Q(4014,10**9)
assert EK<Q(51,10**9)
err=Q(2247863,10**9)+Q(4014,10**9)*(3+2*Q(9605,1000))+Q(51,10**9)
assert err<Q(2338,10**6)
assert 1/(1-R**2)+(A[1]*sig/3)**2<Q(3,2)**2
# The previous R104 error allowance is >= EAlo (all its remaining terms are nonnegative).
# Uniformly increase every previous cap by the worst possible extra residual budget.
cap=Q(3487143186017,10**12)+Q(3,2)*(Q(2338,10**6)-Q(224,100000))
assert cap<Q(3487291,10**6)<Q(349,100)
print('PASS R105: exact scalar shift/decay, source and residual budgets; conditional cap < 3.487291 < 3.49')
