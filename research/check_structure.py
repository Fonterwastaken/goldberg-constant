"""Exact rational checks for R14ABC. Analytic inputs are in the proof note."""
from fractions import Fraction as Q
from math import factorial

def exp_bounds(x,n=24):
    assert 0<=x<=16
    t=x/16
    s=sum((t**j/factorial(j) for j in range(n+1)),Q(0))
    return s**16,(s+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16

def cosh_bounds(x,n=20):
    assert 0<=x<=5
    s=sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))
    return s,s+x**(2*n+2)/factorial(2*n+2)/(1-x*x/Q((2*n+3)*(2*n+4)))

def tanh_bounds(x):
    lo,hi=exp_bounds(2*x)
    return (lo-1)/(lo+1),(hi-1)/(hi+1)

pi0,pi1=Q(157,50),Q(22,7)
L=Q(4584863339,10**9);T=Q(47,10)
assert cosh_bounds(L/2)[1]<5
assert cosh_bounds(T/2)[0]>5

def fourier_gate(L,T,base,eps,der):
    assert pi1/2*(1/L-1/T)<eps
    assert exp_bounds(pi0*pi0/T)[0]>base
    s0=2*Q(base*base,base*base-1)/Q(base-1)
    s1=2*Q(base*base,base*base-1)*Q(base,(base-1)**2)
    assert 4*pi1*eps*s1<der
    return eps*(1+2*s0)

im=fourier_gate(L,T,8,Q(17,2000),Q(1,25))
assert im<Q(27,2000)
a=T*Q(27,2000)
assert a/(1-a*a/2)<Q(1,15)
assert exp_bounds(Q(2,15))[1]<Q(7,6)
assert Q(3,2)*Q(7,6)==Q(7,4)
assert 6*Q(7,6)==7
assert L/T*(1-Q(1,25))>Q(936,1000)
print('PASS: G8 Fourier derivative < 1/25, target-axis distance < 1/15, improved squared cusp caps 7/4 and 7')
L1=Q(3525494348,10**9);T1=Q(17,4)
assert cosh_bounds(L1/2)[1]<3
fourier_gate(L1,T1,10,Q(77,1000),Q(1,4))
print('PASS: G1 Fourier derivative < 1/4')

def check_axis(k,R2,rows,M,first_half):
    A,B,C,D=map(Q,M)
    assert A*D-B*C==1 and A+D==2*k
    assert C==2 or C==4
    assert (A-D)/(2*C)==2
    assert ((A+D)**2-4)/(4*C*C)==R2
    for x,y2,edge,interval in rows:
        assert y2>0 and (x-2)**2+y2==R2
        if len(edge)==1: assert x==edge[0]
        else:
            p,q=edge
            assert (x-(p+q)/2)**2+y2==((p-q)/2)**2
    x,y2=rows[0][:2];den=(C*x+D)**2+C*C*y2
    assert den==1
    assert ((A*x+B)*(C*x+D)+A*C*y2)/den==rows[-1][0]
    assert y2/den**2==rows[-1][1]
    assert all(rows[i][0]<rows[i+1][0] for i in range(len(rows)-1))
    signs=[]
    for i in range(len(rows)-1):
        start,end=rows[i][3],rows[i+1][3]
        assert start!=end
        upper=first_half if i%2==0 else not first_half
        signs.append(1 if (start>end)==upper else -1)
    assert all(s==1 for s in signs)
    assert sum(signs)%2==0
    return sum(signs)//2

rows8=[(Q(4,5),Q(3,50),(Q(1,2),Q(1)),-1),(Q(5,6),Q(5,36),(Q(0),Q(1)),1),(Q(1),Q(1,2),(Q(1),),-1),(Q(2),Q(3,2),(Q(2),),0),(Q(3),Q(1,2),(Q(3),),-1),(Q(19,6),Q(5,36),(Q(3),Q(4)),1),(Q(16,5),Q(3,50),(Q(3),Q(7,2)),-1)]
rows1=[(Q(2,3),Q(2,9),(Q(0),Q(1)),1),(Q(1),Q(1),(Q(1),),-1),(Q(2),Q(2),(Q(2),),0),(Q(3),Q(1),(Q(3),),-1),(Q(10,3),Q(2,9),(Q(3),Q(4)),1)]
assert check_axis(5,Q(3,2),rows8,[13,-10,4,-3],False)==3
assert check_axis(3,Q(2),rows1,[7,-4,2,-1],True)==2
print('PASS: exact modular edge intersections; turning indices G8=3, G1=2 (using the analytic triangle/turning lemma)')

assert 2*pi1*pi1<20
assert 3*20/Q(3,10)+20/Q(9,2)<205
assert L>Q(9,2)
assert exp_bounds(Q(23,10))[1]<10
assert exp_bounds(Q(1))[0]>2
assert Q(97,100)>Q(1,2)
assert Q(97,100)+Q(51,2000)<1
assert 206<90*Q(23,10)
print('PASS: separation > 10^-90 from the analytic annulus and cuff bounds')

theta=Q(1951,2000)
for cap,D,R in [(Q(7,4),Q(5,2),Q(4,5)),(Q(7),Q(3,2),Q(3,5))]:
    defect=4/(cap*exp_bounds(D)[1]*cosh_bounds(R)[1]**4)
    assert defect>1-theta**2
    print('PASS: new pointwise cusp pair cap',cap,'deficit >',float(defect))

def J(t):return t-t**3/3
for D,R in [(Q(3,2),Q(1,2)),(Q(21,10),Q(1,4))]:
    u=tanh_bounds(R)[1];v=tanh_bounds(R+T/2)[0]
    assert 0<=u<=v<=1
    deficit=4/(Q(7,4)*exp_bounds(D)[1])*(J(v)-J(u))
    assert T-deficit<L
    print('PASS: new one-point A pair D,R',D,R,'length <',float(T-deficit))

a=1/cosh_bounds(Q(17,10))[1]**2
t=tanh_bounds(T/2)[0]
assert T-a*t<L
b=1/cosh_bounds(Q(87,50))[1]**2
assert T-b*t-b*b/4*J(t)<L
assert 1/cosh_bounds(Q(17,10))[0]**2<Q(13,100)
coef=Q(13,100)*tanh_bounds(L/2)[0]+Q(87,100)*tanh_bounds(L)[0]
c=1/cosh_bounds(Q(21,10))[1]**2
assert T-2*c*coef<L
print('PASS: any critical at distance <=1.74 excludes G8; both criticals at distance <=2.1 also exclude G8')
print('PASS: all arithmetic checks; global geometry and complete elimination remain open')
