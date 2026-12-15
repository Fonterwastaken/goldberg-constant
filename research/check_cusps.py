"""Exact rational checks only; geometric and Clark-measure premises are external."""
from fractions import Fraction as Q
from math import factorial

def exp_bounds(x,n=20):
    assert 0<=x<=16
    t=x/16
    s=sum((t**j/factorial(j) for j in range(n+1)),Q(0))
    return s**16,(s+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16

def cosh_hi(x,n=16):
    assert 0<=x<=5
    s=sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))
    return s+x**(2*n+2)/factorial(2*n+2)/(1-x*x/Q((2*n+3)*(2*n+4)))

def sinh_hi(x,n=16):
    assert 0<=x<=5
    s=sum((x**(2*j+1)/factorial(2*j+1) for j in range(n+1)),Q(0))
    return s+x**(2*n+3)/factorial(2*n+3)/(1-x*x/Q((2*n+4)*(2*n+5)))

def tanh_bounds(x):
    lo,hi=exp_bounds(2*x)
    return (lo-1)/(lo+1),(hi-1)/(hi+1)

T=Q(47,10); L=Q(4584863339,10**9); theta=Q(1951,2000)
assert cosh_hi(L/2)<5
assert theta*T<L
assert sinh_hi(T/2)**2 < 27
for cap,D,R in [(3,Q(2),Q(4,5)),(12,Q(1),Q(3,5))]:
    defect=4/(cap*exp_bounds(D)[1]*cosh_hi(R)**4)
    assert defect>1-theta**2
    print('PASS: pointwise cusp pair cap',cap,'deficit >',float(defect),' >',float(1-theta**2))

def J(t): return t-t**3/3
for D,R in [(Q(1),Q(1,2)),(Q(3,2),Q(1,4))]:
    u0,u1=tanh_bounds(R);v0,v1=tanh_bounds(R+T/2)
    assert 0<=u0<=u1<=v0<=v1<=1
    deficit=4/(3*exp_bounds(D)[1])*(J(v0)-J(u1))
    assert T-deficit<L
    print('PASS: one-point A cusp pair D,R',D,R,'length <',float(T-deficit))

p=sinh_hi(Q(81,40)); P=p*p
N=1024; scale=10**14; total=0
for i in range(1,N+1):
    s=T*i/(2*N)
    z=(T/N)/(1+P+(2*P-8)*sinh_hi(s)**2)*scale
    total+=z.numerator//z.denominator
bound=T-Q(total,scale)
assert bound<L
print('PASS: one-point kernel displacement <=4.05 gives length <',float(bound))
assert sinh_hi(Q(1,4))**2 < Q(1,12)
assert sinh_hi(Q(1,2))**2 < Q(1,3)
print('PASS: mixed cuff length >1/2; parabolic exponent >=2 gives >1')
print('PASS: numerical implications only; uniform geometric premise remains OPEN')
