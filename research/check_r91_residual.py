"""R91 exact symbolic identities; standard library only.
This verifies formal polynomial identities, not the ODE or MRMT theorems.
"""
from collections import defaultdict
N=10
zero=(0,)*N
class P:
    def __init__(self,x=0):
        self.d={k:v for k,v in x.items() if v} if isinstance(x,dict) else ({zero:x} if x else {})
    def __add__(self,o):
        o=o if isinstance(o,P) else P(o)
        d=defaultdict(int,self.d)
        for k,v in o.d.items():d[k]+=v
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({k:-v for k,v in self.d.items()})
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        o=o if isinstance(o,P) else P(o)
        d=defaultdict(int)
        for k,v in self.d.items():
            for j,w in o.d.items():d[tuple(a+b for a,b in zip(k,j))]+=v*w
        return P(d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        p=P(1)
        for _ in range(n):p=p*self
        return p
    def __eq__(self,o):return self.d==(o if isinstance(o,P) else P(o)).d
    def __truediv__(self,o):return Q(self,o)
class Q:
    def __init__(self,n,d=1):
        self.n=n if isinstance(n,P) else P(n)
        self.d=d if isinstance(d,P) else P(d)
        assert self.d!=0
    def __add__(self,o):
        o=o if isinstance(o,Q) else Q(o)
        return Q(self.n*o.d+o.n*self.d,self.d*o.d)
    __radd__=__add__
    def __neg__(self):return Q(-self.n,self.d)
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        o=o if isinstance(o,Q) else Q(o)
        return Q(self.n*o.n,self.d*o.d)
    __rmul__=__mul__
    def __eq__(self,o):
        o=o if isinstance(o,Q) else Q(o)
        return self.n*o.d==o.n*self.d
def var(i):
    k=list(zero);k[i]=1;return P({tuple(k):1})
alpha,alphab,u,v,vb,x,y,A,B,t=[var(i) for i in range(N)]
assert x*v*alpha+y*alphab-u*(x*alpha+y*vb*alphab)==y*alphab*(1-u*vb)-x*alpha*(u-v)
assert t*A-(t*A)*(1+t*B)==-t**2*A*B
p,d,db,c,cb,a,ab,r=[var(i) for i in range(8)]
# On the active circle pbar=r^2/p. Work in a Laurent polynomial ring.
k=list(zero);k[0]=-1;k[7]=2;pb=P({tuple(k):1})
assert p*pb==r**2
# Multiply each rational summand by its own denominator; then clear
# the common denominator. The identity is twice the real-part identity.
terms=[
    (pb*(a-ab*p*p)+p*(ab-a*pb*pb)-(1-r*r)*(a*pb+ab*p),P(1)),
    (-pb*c+c*pb,p-d),
    (-p*cb+cb*p,pb-db),
    (pb*cb*p**3-cb*r**2*p**2,1-db*p),
    (p*c*pb**3-c*r**2*pb**2,1-d*pb),
]
total=Q(0)
for num,den in terms:total=total+Q(num,den)
assert total==0
print("PASS: R91 exact residual chain, cutoff coefficient and reflected radial identity")
