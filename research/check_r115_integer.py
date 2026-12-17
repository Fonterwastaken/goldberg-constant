"""R115: read the actual Lean literal tables, replay every entry and the
fixed 121-position fold with exact integers. No imported prior totals."""
from fractions import Fraction as Q
from pathlib import Path
import ast,re
from check_r108_g8_signed_boxes import A,D,K,mag,sub,mult,box,ceil,E,pL,pU,S,exp_bounds
root=Path(__file__).resolve().parents[1]
src=(root/'research/upstream/R115G8Integer.lean').read_text()
def read(name):return ast.literal_eval(re.search(r'^def '+name+r' : .*? := (\[.*\])$',src,re.M)[1])
d,k,b,w=map(read,['dTable','kTable','bases','weights'])
s=(root/'research/upstream/R106SourceBoxes.lean').read_text()
u=ast.literal_eval(s.split('def r106_G8_boxU : List (List ℕ) :=',1)[1].split(']]',1)[0].strip()+']]')
R,r,eta=Q(159688,10**6),Q(51,2000),Q(2338,10**6)
alpha=mult(A(1),box(Q(1,3)))
cd=lambda a,b:(a+b-1)//b
get=lambda v,j:v[j+60] if -60<=j<=60 else 0
assert w==[ceil(S*R**j) for j in range(1,71)]
totals=[]; checks=0
for i in range(4):
    l,h=E*Q(i-2,2),E*Q(i-1,2)
    def phase(n):
        x=-2*n*(l if n>=0 else h)
        return exp_bounds(x*(pU if x>=0 else pL),16)[1]
    c=mag(alpha)*phase(1)
    assert 1/(1-R**2)+c*c<Q(9,4)
    base=sub(A(0),mult(alpha,A(-1)))[1]+max(-6*pL*l,-6*pU*l)+3*R*c+Q(3,2)*eta+3*r+sum(mag(A(n))*phase(n)*R**n for n in range(1,11))
    assert b[i]==ceil(S*base)
    v=[S if j==60 else 0 for j in range(121)];total=b[i]
    for j in range(10):
        assert d[i][j]==[ceil(S*mag(D(n,j+1))*phase(n)) for n in range(-10,11)]
        assert k[i][j]==[ceil(S*mag(K(n,j+1))*phase(n)) for n in range(-10,12)]
        v=[cd(sum(u[i][n]*get(v,m-60-(n-6)) for n in range(13)),S*(j+1)) for m in range(121)]
        assert all(x==0 for m,x in enumerate(v) if abs(m-60)>6*(j+1))
        checks+=len(v)
        total+=sum(cd(a*get(v,10-n),S) for n,a in enumerate(k[i][j]))
        total+=sum(cd(sum(cd(a*get(v,p+1+10-n),S) for n,a in enumerate(d[i][j]))*w[p],S) for p in range(70))
    assert total<3490000000000
    totals.append(total)
assert totals==[3487275673441,2878828482124,2347557585708,1889049072951]
assert checks==4840
print('PASS R115: literal tables 1720, weights 70, full fixed-window recurrence',checks,'caps',totals)
