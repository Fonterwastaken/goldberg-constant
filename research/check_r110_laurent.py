"""R110: exact Laurent support and coefficient evaluation regression.
Gaussian rational arithmetic. No numerical quadrature or kernel claim.
"""
from fractions import Fraction as Q
from math import factorial

def C(a=0,b=0): return (Q(a),Q(b))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(x,a): return (x[0]*a,x[1]*a)
def pw(x,n):
    if n<0:
        t=x[0]**2+x[1]**2
        return pw((x[0]/t,-x[1]/t),-n)
    v=C(1)
    while n:
        if n%2:v=mul(v,x)
        x=mul(x,x);n//=2
    return v
def sm(xs):
    v=C()
    for x in xs:v=add(v,x)
    return v
def coeff(p,j):return p.get(j,C())
def conv(p,q,k=1):
    out={}
    for i,a in p.items():
        for j,b in q.items():out[i+j]=add(coeff(out,i+j),scale(mul(a,b),Q(1,k)))
    return {i:x for i,x in out.items() if x!=C()}
def ev(p,z):return sm(mul(a,pw(z,j)) for j,a in p.items())

cases=0;degrees=0;endpoints=0;support=0
for t in range(1,5):
    u={n:C(Q(n+t,50),Q(n*n-t,200)) for n in range(-6,7) if n}
    xi=C(Q(3+t,5),Q(t-3,7))
    A={n:Q((n+11)*(-1 if n%2 else 1),37+t) for n in range(-10,11)}
    B={n:scale(pw(xi,n),a) for n,a in A.items()}
    for z in [C(1),C(Q(3,5),Q(4,5)),C(Q(-5,13),Q(12,13))]:
        v=ev(u,z);V={0:C(1)};sumdeg=C()
        for k in range(1,11):
            V=conv(u,V,k)
            D={n:add(scale(B[n],n**k),C(3 if n==0 and k==1 else 0)) for n in B}
            P=conv(D,V)
            assert all(-10-6*k<=j<=10+6*k for j in P)
            support+=1
            lhs=ev(P,z);rhs=scale(mul(ev(D,z),pw(v,k)),Q(1,factorial(k)))
            assert lhs==rhs
            degrees+=1
            sumdeg=add(sumdeg,lhs)
            if k==10:
                assert coeff(P,70)!=C() and coeff(P,-70)!=C()
                endpoints+=2
        direct=add(scale(v,3),sm(mul(mul(B[n],pw(z,n)),
                    sm(scale(pw(scale(v,n),k),Q(1,factorial(k))) for k in range(11))) for n in B))
        assert direct==add(ev(B,z),sumdeg)
        cases+=1
assert (cases,degrees,support,endpoints)==(12,120,120,24)
print('PASS R110: exact Gaussian rational Laurent evaluation',cases,degrees,support,endpoints)
