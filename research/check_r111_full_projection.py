"""R111: direct exact full Laurent projection, no polynomial tail bound.
All interval arithmetic is rational, inputs from the live R108/R106 tables.
The result is conditional on the actual analytic coefficient identification.
"""
from pathlib import Path
from fractions import Fraction as Q
import ast
from check_r108_g8_signed_boxes import A,D,K,mag,sub,mult,box,ceil,E,pL,pU,S,exp_bounds

root=Path(__file__).resolve().parents[1]
src=(root/'research/upstream/R106SourceBoxes.lean').read_text()
ub=ast.literal_eval(src.split('def r106_G8_boxU : List (List ℕ) :=',1)[1].split(']]',1)[0].strip()+']]')
R,r,eta=Q(159688,10**6),Q(51,2000),Q(2338,10**6)
alpha=mult(A(1),box(Q(1,3)))
cd=lambda a,b:(a+b-1)//b
totals=[];bases=[];tails=[];checks=0;pos=0
for i in range(4):
    l,h=E*Q(i-2,2),E*Q(i-1,2)
    def phase(n):
        x=-2*n*(l if n>=0 else h)
        return exp_bounds(x*(pU if x>=0 else pL),16)[1]
    c=mag(alpha)*phase(1)
    assert 1/(1-R**2)+c*c<Q(9,4)
    C0=sub(A(0),mult(alpha,A(-1)))
    base=(C0[1]+max(-6*pL*l,-6*pU*l)+3*R*c+Q(3,2)*eta
          +sum(mag(A(n))*phase(n)*R**n for n in range(1,11))+3*r)
    total=ceil(S*base);bases.append(total);v={0:S};tail=0
    for k in range(1,11):
        v={j:cd(sum(ub[i][n+6]*v.get(j-n,0) for n in range(-6,7)),S*k)
           for j in range(-6*k,6*k+1)}
        checks+=len(v)
        dv={n:ceil(S*mag(D(n,k))*phase(n)) for n in range(-10,11)}
        kv={n:ceil(S*mag(K(n,k))*phase(n)) for n in range(-10,12)}
        total+=sum(cd(kv[n]*v.get(-n,0),S) for n in kv)
        for j in range(1,71):
            cval=sum(cd(dv[n]*v.get(j-n,0),S) for n in dv)
            term=cd(cval*ceil(S*R**j),S)
            total+=term;pos+=1
            if j>8:tail+=term
            if j>10+6*k:assert term==0
    assert Q(total,S)<Q(349,100)
    totals.append(total);tails.append(tail)
assert (checks,pos)==(2680,2800)
assert bases==[3212231264671,2581691326209,1974242551336,1386339252600],bases
assert totals==[3487275673441,2878828482124,2347557585708,1889049072951],totals
assert tails==[356,360,364,368],tails
print('PASS R111: all 70 positive modes',totals,'scale',S,'source entries',checks,'positive projections',pos)
