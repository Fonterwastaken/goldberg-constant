"""R9 exact certificates. Geometry, hyperbolic comparison and covering theory are not checked by this script."""
from fractions import Fraction as Q
from math import factorial

def atan_bounds(x,n=64):
    s=sum(((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
    return s,s+x**(2*n+1)/Q(2*n+1)
def cosh_hi(x,n=20):
    return sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))+x**(2*n+2)/factorial(2*n+2)/(1-x*x/Q((2*n+3)*(2*n+4)))
def cosh_lo(x,n=20):
    return sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))
def exp_hi(x,n=16):
    t=x/16
    return (sum((t**j/factorial(j) for j in range(n+1)),Q(0))+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16
p,P=Q(3141592653589793,10**15),Q(3141592653589794,10**15)
a,b=atan_bounds(Q(1,2)),atan_bounds(Q(1,3))
assert p<4*(a[0]+b[0])<4*(a[1]+b[1])<P

def E_upper(q,k,L,A,n=65536):
    if k is not None:
        assert cosh_hi(L/2)<k
        assert A*A>Q(k-1,k+1)
    else:
        assert exp_hi(L/2)<(1+A)/(1-A)
    C=2*P*(q-1)
    def F(t):
        x=(C-2*q*min(1,t/A))/L**2
        return min(x,(1-t*t)/(2*t*L)) if t else x
    def w(t): return 4*t*t/(1+t*t)**2
    scale=10**14
    total=0
    for i in range(n):
        lo,hi=Q(i,n),Q(i+1,n)
        z=F(lo)*(w(hi)-w(lo))*scale
        total+=-(-z.numerator//z.denominator)
    return P*P/L+2*P*Q(total,scale)

if __name__=='__main__':
    for q,k,L,A,E,goal,fac,expcap in [
        (3,3,Q(3525494348,10**9),Q(707107,10**6),Q(50786,10000),Q(1977,200000),Q(158739,100000),Q(16055,100)),
        (5,5,Q(4584863339,10**9),Q(816497,10**6),Q(40505,10000),Q(919,40000),Q(13195,10000),Q(57427,1000)),
        (3,None,Q(17,4),Q(786619,10**6),Q(41282,10000),Q(51,2000),Q(158739,100000),Q(62067,1000)),
        (5,None,Q(47,10),Q(825869,10**6),Q(39453,10000),Q(51,2000),Q(13195,10000),Q(51692,1000))]:
        e=E_upper(q,k,L,A)
        assert e<E
        delta=Q(999999,10**6)
        assert delta**2<1-Q(26,1000)**(2*q)
        assert fac**q<(1+delta)**2
        assert exp_hi(E)<expcap
        assert goal*expcap<fac
        print('PASS: q=',q,' E<',E,' and r>',goal,' under geometric inputs')
    for k,T,D,rootlo in [(3,Q(17,4),Q(4,5),Q(28284,10000)),(5,Q(47,10),Q(14,5),Q(48989,10000))]:
        assert rootlo**2<k*k-1
        assert cosh_hi((D+T)/2)<(k+rootlo)*cosh_lo(D/2)
        print('PASS: one-point kernel displacement criterion',k,T,D)
