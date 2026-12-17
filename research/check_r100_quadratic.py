"""R100 exact quadratic G1 certificate; no 8-step coefficient recurrence.

All inputs are read from the current Lean arrays and the R88 replay.
The analytic interpretation of those arrays is not certified by Python.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
from runpy import run_path
d=run_path(str(Path(__file__).with_name("check_r88_g1.py")))
R,U,S=d["R"],d["U"],d["S"]
assert R==Q(159688,1000000) and U==Q(76,100) and S==10**9
assert d["EA"]<Q(443,1000) and d["utail"]<Q(3,1000)
assert sum(abs(n)*d["W"][n] for n in d["W"] if 1<=abs(n)<=4)<Q(233,10)
def expupper(x):
    assert 0<=x<14
    return sum(x**j/factorial(j) for j in range(13))+x**13/factorial(13)/(1-x/14)
def w(j):
    return j*R**j if j>0 else Q(0)
caps=[Q(929,1000),Q(645,1000),Q(593,1000),Q(748,1000)]
for i,(ur,ar) in enumerate(zip(d["boxesU"],d["boxesA"])):
    u={n:Q(x,S) for n,x in zip(range(-3,4),ur)}
    a={n:Q(x,S) for n,x in zip(range(-4,5),ar)}
    T=[-3,-2,-1,1,2,3]
    base=2*sum(u[j]*w(j) for j in u)+sum(a[n]*w(n) for n in T)
    lin=sum(a[n]*abs(n)*u[j]*w(n+j) for n in T for j in u)
    quad=sum(a[n]*n*n*u[j]*u[k]*w(n+j+k)/2 for n in T for j in u for k in u)
    omitted=sum(a[n]*expupper(abs(n)*U) for n in (-4,4))
    rem=sum(a[n]*(expupper(abs(n)*U)-1-abs(n)*U-(abs(n)*U)**2/2) for n in T)
    residual=Q(443,1000)+Q(3,1000)*(2+2*Q(233,10))+omitted+rem
    bound=base+lin+quad+R/(1-R**2)*residual
    assert bound<caps[i]<Q(94,100)<Q(99,100)
    print("PASS R100 box",i,"projection + residual <",caps[i])
print("PASS: R100 quadratic G1 certificate < .94, conditional on actual analytic inputs")
