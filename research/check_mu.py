"""Exact rational certificate for harmonic barrier; analytic inputs in MU_CUTOFF.md."""
from fractions import Fraction as Q
from math import comb
lam=Q(915719,10**6)
bs=[Q(7,4),Q(2),Q(5,2)]
cs=[Q(32008,10**6),Q(-366488,10**6),Q(-135403,10**6)]
terms=[(1-lam,Q(1),Q(0)),(-lam/2,Q(1),Q(1))]
for b,c in zip(bs,cs):
    terms += [(-c*(b-1),(b-1)**2,Q(1)),(c*(b+1),(b+1)**2,Q(1)),
              (-c*(2*b-1)/b,(2*b-1)**2,4*b*b),(-c*(2*b+1)/b,(2*b+1)**2,4*b*b)]
merged={}
for c,a,b in terms:
    assert a>0 and b>=0
    d=(Q(1),b/a)
    merged[d]=merged.get(d,Q(0))+c/a
terms=[(c,a,b) for (a,b),c in merged.items() if c]
def mul(P,R):
    out=[Q(0)]*(len(P)+len(R)-1)
    for i,p in enumerate(P):
        for j,r in enumerate(R):out[i+j]+=p*r
    while len(out)>1 and not out[-1]:out.pop()
    return out
def prod(factors):
    out=[Q(1)]
    for f in factors:out=mul(out,f)
    return out
n=sum(b!=0 for c,a,b in terms)
P=[Q(0)]*(n+1)
for i,(c,a,b) in enumerate(terms):
    R=prod([[aa,bb] for j,(_,aa,bb) in enumerate(terms) if i!=j and bb!=0])
    for j,r in enumerate(R):P[j]+=c*r
while not P[-1]:P.pop()
n=len(P)-1
bern=[sum(P[i]*Q(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]
assert all(b>0 for b in bern)
shift=[sum(P[i]*comb(i,k) for i in range(k,n+1)) for k in range(n+1)]
assert all(c>0 for c in shift)
print(f'PASS: boundary barrier, degree {n}, all Bernstein and shifted coefficients positive')
C=lam+sum(2*c/(b*b-Q(1,2)) for b,c in zip(bs,cs))
sqrt2lo=Q(1414213562,10**9)
assert sqrt2lo>0 and sqrt2lo**2<2 and C>0
assert sqrt2lo*C>Q(96757,100000)
cut=Q(51,2000)
assert Q(22,7)*(1-Q(96757,100000))/4 < cut-cut**3/3
print('PASS: W(center)>0.96757; mu<51/2000=0.0255 (using the published conformal formula)')
