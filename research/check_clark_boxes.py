"""Conditional exact Clark certificate. Input bounds need separate geometric proof.
Examples are synthetic, NOT realized configurations or a cover of G8 moduli.
All anchors and cusp lift IDs use one common lifted axis.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache

T=Q(47,10); L=Q(4584863339,10**9)
@lru_cache(None)
def exp_hi(x):
    assert 0<=x<=16
    t=x/16; n=16
    s=sum((t**j/factorial(j) for j in range(n+1)),Q(0))
    return (s+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16
@lru_cache(None)
def cosh_hi(x):
    assert 0<=x<=16
    n=32
    s=sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))
    return s+x**(2*n+2)/factorial(2*n+2)/(1-x*x/Q((2*n+3)*(2*n+4)))

def length_upper(records,N=512):
    """Records: (target lift ID, source lift pair, Dmax,Rmax,anchor_lo,anchor_hi,cap).
    Source lift identifiers must be canonical within each target group.
    Input bounds must hold over the whole geometry box.
    """
    assert isinstance(N,int) and N>0
    seen=set(); caps={}; owners={}; packed=[]
    for eta,pair,D,R,a,b,C in records:
        assert len(pair)==2 and pair[0]!=pair[1]
        key=(eta,frozenset(pair)); assert key not in seen; seen.add(key)
        for xi in pair:
            assert owners.setdefault(xi,eta)==eta
        assert 0<=a<=b<=1 and 0<=D<=16 and 0<=R and R+T<=16
        assert C in (Q(7,4),Q(7)) and caps.setdefault(eta,C)==C
        packed.append((eta,4/(C*exp_hi(D)),R,a,b))
    scale=10**14; total=0
    for i in range(N):
        u,v=Q(i,N),Q(i+1,N);groups={}
        for eta,coef,R,a,b in packed:
            s=R+T*max(abs(u-b),abs(v-a))
            value=coef/cosh_hi(s)**4
            groups[eta]=groups.get(eta,Q(0))+value
        deficit=min(Q(1),max(groups.values(),default=Q(0)))
        val=deficit*scale/N
        total+=val.numerator//val.denominator
    return T*(1-Q(total,scale)/2)

if __name__=='__main__':
    p=('eta',('a','b'),Q(11,5),Q(1,2),Q(7,20),Q(7,20),Q(7,4))
    q=('eta',('c','d'),Q(11,5),Q(1,2),Q(13,20),Q(13,20),Q(7,4))
    q_other=('eta_other',)+q[1:]
    a,b,c,d=length_upper([p]),length_upper([q]),length_upper([p,q]),length_upper([p,q_other])
    assert a>L and b>L and c<L and d>L
    try: length_upper([p,p]); raise RuntimeError('duplicate accepted')
    except AssertionError: pass
    print('PASS: synthetic single-pair bounds',float(a),float(b),'do not exclude')
    print('PASS: synthetic same-target aggregate length upper',float(c),'< L')
    print('PASS: synthetic different-target maximum',float(d),'> L; no invalid cross-target summation')
    print('PASS: duplicate rejection; zero actual moduli boxes certified by this example')
