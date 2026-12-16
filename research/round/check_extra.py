"""Exact scalar checks for three additional profiles. Analytic premises in PROOF.md."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
from cert_extra import I, PI, exp, log, sqrt
r=Q(51,2000);R=Q(159688,10**6)
assert R*R>r and R<Q(1,2)
assert exp(-PI*PI/log(9+sqrt(80))).lo()>r
# all cyclic reduced words of length <=7; BE trace estimate provides coverage
M={'A':(1,2,0,1),'a':(1,-2,0,1),'B':(1,0,-2,1),'b':(1,0,2,1)}
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
rs=defaultdict(set)
for n in range(3,8):
    for w in product(M,repeat=n):
        if any(w[i].swapcase()==w[(i+1)%n] for i in range(n)):continue
        m=w.count('A')-w.count('a');k=w.count('B')-w.count('b')
        if not m>k>0:continue
        x=(1,0,0,1)
        for l in w:x=mul(x,M[l])
        tr=x[0]+x[3]
        if abs(tr)<=14:rs[(m,k,tr)].add(min(''.join(w[i:]+w[:i]) for i in range(n)))
assert dict(rs)=={(2,1,-6):{'AAB'},(3,1,-10):{'AAAB'},(3,2,10):{'AABAB'},(4,1,-14):{'AAAAB'},(4,3,-14):{'AABABAB'}}
print('PASS: complete cyclic word enumeration up to length seven, trace <=14')
allA=json.loads(Path(__file__).with_name('extra_coefficients.json').read_text())
for m,n,k,center,a2 in [(3,1,5,3,Q(6)),(4,1,7,4,Q(12)),(4,3,7,2,Q(4,3))]:
    word=next(iter(next(v for (mm,nn,tr),v in rs.items() if mm==m and nn==n)))
    A0,B0,C0,D0=(1,0,0,1)
    for ch in word:A0,B0,C0,D0=mul((A0,B0,C0,D0),M[ch])
    assert Q(A0-D0,2*C0)==center and Q((A0+D0)**2-4,4*C0*C0)==a2
    L=2*log(k+sqrt(k*k-1))
    if k==5:
        E=Q(5063,100000); U=Q(26,100);sig=Q(1376,1000);q=Q(208,1000);b=Q(38,100);M0=640
    else:
        E=Q(622,100000); U=Q(31,1000);sig=Q(104,100);q=Q(285,1000);b=Q(31,100);M0=660
    assert (PI/(2*L)-log(1/r)/(4*PI)).hi()<E
    assert exp(2*PI*I(E)).hi()<sig
    assert q*sig*exp(U).hi()<b
    assert (4*PI*I(2*E)*(I(R)/(1-R)+I(R**3)/(1-R**3))/(1-R**4)).hi()<U
    A={int(j):tuple(map(Q,v)) for j,v in allA[f'{m},{n}'].items()}
    assert set(A)==set(range(-16,17))
    ab=lambda j:max(map(abs,A[j]))
    W=sum(ab(j)*sig**abs(j)*(exp(abs(j)*U).hi()-1) for j in A if j)+2*M0*b**17/(1-b)
    pos=sum(ab(j)*sig**j*R**j for j in range(1,17))+M0*b**17/(1-b)
    neg=m*r/(1-r)
    cap=A[0][1]+2*m*PI.hi()*E+W+pos+R*(m*U+W)+neg
    assert exp(Q(349,300)).hi()<(1+r)/(2*R)
    low=m*Q(349,300)
    assert cap<low,(m,n,float(cap),float(low))
    print('PASS profile',m,n,'Jensen upper <',float(cap),'required >',float(low))
print('PASS: all three extra profiles; no finite-core or radial-slit lemma needed')
