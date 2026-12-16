"""R90 exact derivative projection budget, using the R88 replay as input.
The kernel identity is mathematical, not asserted by this scalar check.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
d=run_path(str(Path(__file__).with_name("check_r88_g1.py")))
R=d["R"]
assert d["err"]<Q(533,1000) and d["poly"]<18
assert d["outs"]==[803012636,581624176,526904158,638940946]
kernel=R/(1-R**2)
tail=18*R**7*(7-6*R)/(1-R)**2
budget=Q(533,1000)*kernel+tail
assert budget<Q(878,10000)
bounds=[Q(n-91000000,10**9)+budget for n in d["outs"]]
assert max(bounds)<Q(4,5)
assert max(bounds)<Q(799762,1000000)
print("PASS: direct Cauchy projection G1 < .799762 < .8")
