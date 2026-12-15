"""Exact rational checks for R5. Analytic inputs are in PROOF.md.
No floating point calculations are used in assertions."""
from fractions import Fraction as Q
from math import factorial
from itertools import combinations

def exp_upper(x,n=48):
    assert 0<=x<n+2
    return sum((x**k/factorial(k) for k in range(n+1)),Q(0))+x**(n+1)/factorial(n+1)/(1-x/Q(n+2))

def atan_bounds(x,n=20):
    assert 0<x<1 and n%2==0
    s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    return s,s+x**(2*n+1)/Q(2*n+1)

p0,p1=Q(314159265358979,10**14),Q(314159265358980,10**14)
a,b=atan_bounds(Q(1,5)); c,d=atan_bounds(Q(1,239))
assert p0<16*a-4*d and 16*b-4*c<p1
r0=Q(26,1000)
# For k>=3, bound the radical in the radial-slit inequality.
rad=Q(999999,1000000)
assert 1-r0**6>rad**2
fac={3:Q(158739,100000),4:Q(14142,10000),5:Q(13195,10000)}
for k,c in fac.items(): assert c**k<(1+rad)**2
# Lower bounds for 2 acosh(k).
for k,l,s in [(5,Q(458486,100000),Q(489897,100000)),(7,Q(52678,10000),Q(69282,10000))]:
    assert s*s<k*k-1 and exp_upper(l/2)<k+s
# Trace >= 14 excluded by Dubinin plus usual cyclic cylinder modulus.
assert 2*p1*p1/Q(52678,10000)<Q(3748,1000)
assert Q(31,1000)*exp_upper(Q(3748,1000))<fac[5]
print('PASS: absolute trace >=14 implies r>0.031, contradiction if r<=0.026')
# R3 finite-core inequality gives ell < 19/4.
# E=2*pi*M(ell,5)=2*pi^2/ell-2*pi/ell*atan(ell/(8*pi)).
def E0_upper(l):
    x=l/(8*p1)
    alo,_=atan_bounds(x)
    return 2*p1*p1/l-2*p0*alo/l
lmax=Q(19,4)
assert E0_upper(lmax)<Q(3910,1000)
assert r0*exp_upper(Q(3910,1000))<fac[5]
assert exp_upper(lmax/2)<11
print('PASS: ell<19/4, exp(-collar_width)<5/6')
# Refined bound: cusp depth v has distance >= w+v, exp(-w)<a0.
l=Q(458486,100000); y=Q(1,9); a0=Q(5,6)
x=l/(8*p1-10*y)
alo,_=atan_bounds(x)
_,ahi=atan_bounds(a0*y)
tail=ahi-a0*y/(1+(a0*y)**2)
E=2*p1*p1/l-2*p0*alo/l+40*p1*tail/(a0*l*l)
e=Q(405061,100000)
assert E<e, (float(E),float(e))
for k,goal in [(5,Q(2297,100000)),(4,Q(2462,100000)),(3,Q(2763,100000))]:
    assert goal*exp_upper(e)<fac[k], (k,float(goal*exp_upper(e)),float(fac[k]))
    print(f'PASS: q=5, at most {k} radial rays implies r>{goal} (if r<=0.026)')
# Exact enumeration of positive words with three A and two B.
A=(1,2,0,1); B=(1,0,-2,1); I=(1,0,0,1)
def mul(X,Y):
    a,b,c,d=X; e,f,g,h=Y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def canon(w): return min(w[i:]+w[:i] for i in range(len(w)))
words={}
for inds in combinations(range(5),2):
    w=''.join('B' if i in inds else 'A' for i in range(5)); X=I
    for c in w: X=mul(X,A if c=='A' else B)
    words[canon(w)]=X[0]+X[3]
assert words=={'AAABB':-22,'AABAB':10}
print('PASS: positive word cyclic classes:',words)
print('PASS: all exact arithmetic checks (geometry not machine-verified)')
