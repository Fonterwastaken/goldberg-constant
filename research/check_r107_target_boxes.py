"""R107: independently reproduce all shifted G1 entries using exact rationals."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re,ast
root=Path(__file__).resolve().parents[1]
src=(root/'research/numerics/DFT65_21.lean').read_text()
def arr(name):
    p=src.split('def '+name+' ',1)[1].split('\ndef ',1)[0]
    return [[int(x) for x in a.split(',')] for a in re.findall(r'\[(-?\d+(?:,-?\d+)*)\]',p)][::-1]
lo,hi=arr('lowerQ'),arr('upperQ')
s=(root/'Goldberg/R88G1Table.lean').read_text().split('def r88_boxA : List (List ℕ) :=',1)[1]
box=ast.literal_eval(s.split(']]',1)[0].strip()+']]')
pL,pU=Q(314159265358979323846,10**20),Q(314159265358979323847,10**20)
E=Q(15359,10**5)
def poly(x):return sum((x/4)**j/factorial(j) for j in range(16))
def exp_upper(x):
    assert abs(x)<=4
    return (poly(x)+(x/4)**16*17/(factorial(16)*16))**4 if x>=0 else 1/poly(-x)**4
def ceil(x):return -((-x.numerator)//x.denominator)
for i in range(4):
    l=E*(i-2)/2;h=E*(i-1)/2
    for j in range(-4,5):
        if not j:continue
        n=abs(j);side=int(j<0)
        A=min(Q(max(abs(lo[side][n]),abs(hi[side][n])),10**12),1500*Q(82,1000)**n)
        x=-2*j*(l if j>0 else h)
        x*=pU if x>=0 else pL
        assert ceil(A*exp_upper(x)*10**9)==box[i][j+4]
print('PASS R107: 32 exact shifted G1 ceilings, live DFT and R88 table')
