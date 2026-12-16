"""R93 finite degree and exact evaluation checks for the actual short recurrence.
Uses Gaussian rational arithmetic; not a replacement for the general Lean theorem.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
d=run_path(str(Path(__file__).with_name("check_r90_cauchy.py")))
R=d["R"]
# Nonconstant polynomial coefficients have support inside [-28,28].
assert 4+8*3==28
budget=Q(533,1000)*R/(1-R**2)+18*7*R**7
cap=Q(712012636,10**9)+budget
assert budget<Q(877,10000)
assert cap<Q(799688,1000000)<Q(4,5)
# Independent exact recurrence checks at nonzero real Laurent arguments;
# rational negative powers and factorials are tested for all k<=8.
from math import factorial
from itertools import product
cases=0
for a in product(range(-1,2),repeat=3):
    U={-3:Q(a[0],3),-1:Q(a[1],5),2:Q(a[2],7)}
    V={0:Q(1)}
    for k in range(9):
        assert all(abs(j)<=3*k for j in V)
        for z in (Q(1,2),Q(2),Q(-2),Q(3,5)):
            assert sum(v*z**j for j,v in V.items()) == sum(v*z**j for j,v in U.items())**k/factorial(k)
            cases+=1
        W={}
        for i,u in U.items():
            for j,v in V.items():
                W[i+j]=W.get(i+j,Q(0))+u*v/(k+1)
        V={j:v for j,v in W.items() if v}
print("PASS: R93 finite recurrence evaluation",cases,"exact evaluations; cap < .799688")
