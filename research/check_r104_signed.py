"""Exact Gaussian-rational regression for R104, not Lean acceptance."""
from fractions import Fraction as Q
from math import factorial
from random import Random
Z=(Q(0),Q(0)); O=(Q(1),Q(0))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,s): return (a[0]*s,a[1]*s)
def power(a,n):
    if n<0:
        d=a[0]**2+a[1]**2
        return power((a[0]/d,-a[1]/d),-n)
    r=O
    for _ in range(n): r=mul(r,a)
    return r
def total(xs):
    r=Z
    for x in xs:r=add(r,x)
    return r
def conv(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():c[i+j]=add(c.get(i+j,Z),mul(x,y))
    return c
rng=Random(104)
def rand():return (Q(rng.randrange(-3,4),7),Q(rng.randrange(-3,4),7))
count=0;endpoint=0;projection=0
for sample in range(12):
    xi=(Q(3,5),Q(4,5)) if sample%2 else (Q(4,5),Q(1,5))
    w=rand(); A={j:rand() for j in range(-10,11)}
    a=scale(A[1],Q(1,3)); c=mul(a,xi)
    u={j:rand() for j in range(-6,7) if j}
    v={0:O}; P={0:A[0]}
    for n in range(-10,11):
        if n:P[n]=mul(A[n],power(xi,n))
    for k in range(1,11):
        v={j:scale(x,Q(1,k)) for j,x in conv(v,u).items()}
        D={n:scale(A[n],n**k) for n in range(-10,11) if n}
        D[0]=(Q(3),Q(0)) if k==1 else Z
        if k==1:assert sub(D[1],mul(a,D[0]))==Z
        B={n:mul(D[n],power(xi,n)) for n in D}
        C=conv(B,v)
        left=sub(C.get(0,Z),mul(c,C.get(-1,Z)))
        terms={n:mul(mul(sub(D.get(n,Z),mul(a,D.get(n-1,Z))),power(xi,n)),v.get(-n,Z)) for n in range(-10,12)}
        right=total(terms.values());assert left==right;count+=1
        if terms[11]!=Z:
            assert total(x for n,x in terms.items() if n!=11)!=left
            endpoint+=1
        for j,x in C.items():P[j]=add(P.get(j,Z),x)
    # Compare zero coefficient of direct product of finite Laurent polynomial
    # with a sufficiently long geometric kernel, against the closed functional.
    K={-j:power(w,j) for j in range(max(P)+1)};K[1]=neg(c)
    direct=conv(P,K).get(0,Z)
    closed=sub(total(mul(x,power(w,j)) for j,x in P.items() if j>=0),mul(c,P.get(-1,Z)))
    assert direct==closed;projection+=1
print(f'PASS signed identities: {count}; nonzero shifted endpoint checks: {endpoint}; finite kernel evaluations: {projection}')
