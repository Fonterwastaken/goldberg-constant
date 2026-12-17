"""R109: direct outward replay of all four G8 projection caps.
Uses live DFT/source tables and R105 residual; no old R74/R105 total
is used as an input. Conditional on the analytic identifications.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re, ast
from check_r108_g8_signed_boxes import A,D,K,mag,sub,mult,box,ceil,E,pL,pU,S,exp_bounds

root=Path(__file__).resolve().parents[1]
src=(root/'research/upstream/R106SourceBoxes.lean').read_text()
ub=ast.literal_eval(src.split('def r106_G8_boxU : List (List ℕ) :=',1)[1].split(']]',1)[0].strip()+']]')
R,r,U,sig,eta=Q(159688,10**6),Q(51,2000),Q(26,100),Q(1376,1000),Q(2338,10**6)
def exp_hi(x):
    if x<0:return exp_bounds(x,16)[1]
    y=x/4
    assert y<17
    p=sum(y**j/factorial(j) for j in range(16))
    return (p+y**16/factorial(16)/(1-y/17))**4
alpha=mult(A(1),box(Q(1,3)))
poly=3*U+sum(mag(A(n))*sig**abs(n)*exp_hi(abs(n)*U) for n in range(-16,17) if n)
cd=lambda a,b:(a+b-1)//b
totals=[];bases=[];checks=0
for i in range(4):
    l,h=E*Q(i-2,2),E*Q(i-1,2)
    def phase(n):
        x=-2*n*(l if n>=0 else h)
        return exp_hi(x*(pU if x>=0 else pL))
    c=mag(alpha)*phase(1)
    assert 1/(1-R**2)+c*c<Q(9,4)
    C0=sub(A(0),mult(alpha,A(-1)))
    base=(C0[1]+max(-6*pL*l,-6*pU*l)+3*R*c+Q(3,2)*eta
          +sum(mag(A(n))*phase(n)*R**n for n in range(1,9))
          +poly*R**9/(1-R)+3*r)
    total=ceil(S*base);bases.append(total);v={0:S}
    for k in range(1,11):
        v={j:cd(sum(ub[i][n+6]*v.get(j-n,0) for n in range(-6,7)),S*k)
           for j in range(-6*k,6*k+1)}
        checks+=len(v)
        total+=sum(cd(ceil(S*mag(K(n,k))*phase(n))*v.get(-n,0),S) for n in range(-10,12))
        for j in range(1,9):
            cval=sum(cd(ceil(S*mag(D(n,k))*phase(n))*v.get(j-n,0),S) for n in range(-10,11))
            total+=cd(cval*ceil(S*R**j),S)
    assert Q(total,S)<Q(349,100)
    totals.append(total)
assert checks==2680
assert bases==[3212231913595,2581691975134,1974243200261,1386339901526],bases
assert totals==[3487276322009,2878829130689,2347558234269,1889049721509],totals
print('PASS R109: direct conditional G8 caps',totals,'scale',S,'source recurrence entries',checks)
