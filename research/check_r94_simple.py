"""R94: simpler standard-exponential error budget, exact arithmetic.
Replays the actual DFT endpoints and corrected finite recurrence first.
No analytic theorem or kernel acceptance is inferred from this script.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from runpy import run_path
d=run_path(str(Path(__file__).with_name("check_r88_g1.py")))
A,W,R,U,sig,EA,utail=[d[x] for x in ('A','W','R','U','sig','EA','utail')]
T=[n for n in A if 1<=abs(n)<=4]
weighted=sum(abs(n)*W[n] for n in T)
Taylor=sum(A[n]*sig**abs(n)*2*(abs(n)*U)**9/factorial(9) for n in T)
poly=2*U+sum(W[n] for n in T)
assert EA<Q(443,1000)
assert utail<Q(3,1000)
assert weighted<Q(233,10)
assert Taylor<Q(36,10000)
assert poly<18
residual=Q(443,1000)+Q(3,1000)*(2+2*Q(233,10))+Q(36,10000)
assert residual<Q(593,1000)
budget=Q(593,1000)*R/(1-R**2)+18*7*R**7
assert budget<Q(976,10000)
cap=Q(max(d['outs'])-91000000,10**9)+Q(976,10000)
assert cap==Q(809612636,10**9)<Q(81,100)<Q(99,100)
print("PASS: R94 simpler analytic budget; conditional cap 809612636 / 10^9 < .81 < .99")
