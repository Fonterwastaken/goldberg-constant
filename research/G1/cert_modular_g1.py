"""Independent integer-interval certificate for the target modular Fourier coefficients.
No external libraries. Every operation rounds outward to 10^-42. Elementary
functions are enclosed by Taylor series with explicit remainder bounds.
"""
from fractions import Fraction as Q
from math import isqrt, factorial
from pathlib import Path
import json
S=10**42

def ceild(a,b):
    assert b>0
    return -((-a)//b)

class I:
    __slots__=('l','h')
    def __init__(self,x=0):
        if isinstance(x,I):self.l,self.h=x.l,x.h;return
        x=Q(x);self.l=x.numerator*S//x.denominator;self.h=ceild(x.numerator*S,x.denominator)
    @classmethod
    def raw(cls,l,h):
        assert l<=h
        z=cls.__new__(cls);z.l,z.h=l,h;return z
    def __add__(self,y):
        y=I(y);return I.raw(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.h,-self.l)
    def __sub__(self,y):return self+-I(y)
    def __rsub__(self,y):return I(y)+-self
    def __mul__(self,y):
        y=I(y);v=[a*b for a in (self.l,self.h) for b in (y.l,y.h)]
        return I.raw(min(v)//S,ceild(max(v),S))
    __rmul__=__mul__
    def inv(self):
        assert self.l>0 or self.h<0
        if self.h<0:return -(-self).inv()
        return I.raw(S*S//self.h,ceild(S*S,self.l))
    def __truediv__(self,y):return self*I(y).inv()
    def __rtruediv__(self,y):return I(y)*self.inv()
    def __pow__(self,n):
        assert isinstance(n,int)
        if n<0:return (self.inv())**(-n)
        out=I(1);a=self
        while n:
            if n%2:out=out*a
            n//=2
            if n:a=a*a
        return out
    def absmax(self):return max(abs(self.l),abs(self.h))
    def lo(self):return Q(self.l,S)
    def hi(self):return Q(self.h,S)
    def inflate(self,e):
        e=I(e);assert e.l>=0
        return I.raw(self.l-e.h,self.h+e.h)
    def box(self,scale=10**12):return Q(self.l*scale//S,scale),Q(ceild(self.h*scale,S),scale)

def sqrt(x):
    x=I(x);assert x.l>=0
    l=isqrt(x.l*S);h=isqrt(x.h*S)
    if h*h<x.h*S:h+=1
    return I.raw(l,h)

# arctangent via alternating series, with exact remainder bounds.
def atan_small(x,N=80):
    x=Q(x);assert 0<=x<1 and N%2==0
    a=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N)),Q(0));b=a+x**(2*N+1)/(2*N+1)
    return I.raw(I(a).l,I(b).h)
PI=4*(atan_small(Q(1,2))+atan_small(Q(1,3)))
assert Q(3141592653589793,10**15)<PI.lo()<PI.hi()<Q(3141592653589794,10**15)

# exp on interval; positive endpoint evaluation with argument divided by 16.
def exp_nonneg(x):
    x=I(x);assert 0<=x.l<=x.h<=16*S
    t=x/16;term=I(1);a=term
    for k in range(1,41):
        term=term*t/k;a+=term
    tail=term*t/41/(1-t/42)
    return I.raw(a.l,a.h+tail.h)**16

def exp(x):
    x=I(x)
    if x.l>=0:return exp_nonneg(x)
    if x.h<=0:return exp_nonneg(-x).inv()
    return I.raw(exp_nonneg(I.raw(-x.l,-x.l)).inv().l,exp_nonneg(I.raw(x.h,x.h)).h)

# log via atanh series. The absolute tail after j=N-1 is <=
# 2 |t|^(2N+1)/((2N+1)(1-|t|^2)).
def log_near(x):
    x=I(x);assert x.l>0
    t=(x-1)/(x+1);ta=I.raw(t.absmax(),t.absmax());assert ta.h<S
    t2=t*t;ta2=ta*ta;v=t;vabs=ta;a=I(0)
    for j in range(100):
        a+=v/(2*j+1);v*=t2;vabs*=ta2
        tail=2*vabs/(2*j+3)/(1-ta2)
        if tail.h<10**7:break # < 10^-35; rigorous bound even if loop exhausts
    return (2*a).inflate(tail)
LOG2=log_near(I(2))

def log(x):
    x=I(x);assert x.l>0
    k=0
    while x.l+x.h>4*S:x=x/2;k+=1
    while x.l+x.h<2*S:x=x*2;k-=1
    return log_near(x)+k*LOG2

# Period reduction by an arbitrary integer (chosen by integer arithmetic)
# is exact since PI encloses the same mathematical pi.
def sincos(x):
    x=I(x);k=(x.l+x.h+2*PI.l)//(4*PI.l);x=x-2*k*PI
    assert x.absmax()<=4*S
    x2=x*x;st=x;ct=I(1);a=st;b=ct
    for j in range(1,36):
        st=-st*x2/((2*j)*(2*j+1));ct=-ct*x2/((2*j-1)*(2*j));a+=st;b+=ct
    # Taylor remainder by the bounded real derivatives of sine/cosine.
    e=Q(4)**71/factorial(71)+Q(4)**72/factorial(72)
    return a.inflate(e),b.inflate(e)

def sin(x):return sincos(x)[0]
def cos(x):return sincos(x)[1]

class C:
    __slots__=('r','i')
    def __init__(self,r=0,i=0):
        if isinstance(r,C):self.r,self.i=r.r,r.i;return
        self.r,self.i=I(r),I(i)
    def __add__(self,z):z=C(z);return C(self.r+z.r,self.i+z.i)
    __radd__=__add__
    def __neg__(self):return C(-self.r,-self.i)
    def __sub__(self,z):return self+-C(z)
    def __rsub__(self,z):return C(z)+-self
    def __mul__(self,z):
        z=C(z);return C(self.r*z.r-self.i*z.i,self.r*z.i+self.i*z.r)
    __rmul__=__mul__
    def abs2(self):return self.r*self.r+self.i*self.i
    def __truediv__(self,z):
        z=C(z);d=z.abs2();assert d.l>0
        w=self*C(z.r,-z.i);return C(w.r/d,w.i/d)
    def __rtruediv__(self,z):return C(z)/self

def cexp(z):
    z=C(z);sn,cs=sincos(z.i);e=exp(z.r);return C(e*cs,e*sn)

L=2*log(3+sqrt(8));a=sqrt(2);p=PI
assert Q(3525494348,10**9)<L.lo()<L.hi()<Q(3525494349,10**9)
# On |y| <= 2/5, denominator lies between 2-2 sin(2L/5) and 8.
Yenv=Q(2,5)
assert (2*a*cos(L*I(Yenv))/8).lo()>Q(55,1000)
assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<120
assert exp(-p*I(Q(55,1000))).hi()<Q(85,100)
# |Re H| < log16 + 120*pi + 8*q/(1-q)^2 + 4*pi*Yenv < 700.
assert (log(16)+120*p+8*I(Q(85,100))/(1-I(Q(85,100)))**2+4*p*I(Yenv)).hi()<700
q0=Q(82,1000)
assert exp(-2*p*I(Yenv)).hi()<q0 and Q(1400)/(1-q0*q0)<1500
Y=Q(1,20);N=128;J=100;K=16
assert (2*a*cos(L*I(Y))/8).lo()>Q(34,100)
assert exp(-p*I(Q(34,100))).hi()<Q(35,100)
q1=Q(35,100);ptail=8*q1**(J+1)/((1-q1)*(1-q1**(J+1)))
assert ptail<Q(1,10**22)
assert (I(q0)*exp(2*p*I(Y))).hi()<Q(113,1000)
alias=2*1500*Q(113,1000)**(N-K)/(1-Q(113,1000)**N)
assert alias<Q(1,10**45)
err=Q(1,10**22)+Q(1,10**45)

def logabs(x,y):
    t=C(0,1)*cexp(C(L*I(x),L*I(y)))
    tau=2+C(a)*(t-1)/(1+t)
    q=cexp(C(0,p)*tau)
    assert q.abs2().hi()<q1*q1
    qn=q;v=log(16)-p*tau.i
    for n in range(1,J+1):
        w=1+qn
        v+=4*((-1)**n)*log(w.abs2())
        qn=qn*q
    return v

B=[]
for y in (Y,-Y):
    sums=[I(0) for n in range(K+1)]
    for i in range(N):
        x=Q(i,N)-Q(1,2);v=logabs(x,y)
        cs=cos(2*p*I(x));c0,c1=I(1),cs
        sums[0]+=v;sums[1]+=v*c1
        for n in range(2,K+1):
            c0,c1=c1,2*cs*c1-c0;sums[n]+=v*c1
    B.append([(v/N).inflate(err) for v in sums])
A={0:((B[0][0]+B[1][0])/2).box()}
for n in range(1,K+1):
    e=exp(2*p*n*I(Y));den=e**2-e**(-2)
    A[n]=(2*(e*B[1][n]-B[0][n]/e)/den).box()
    A[-n]=(2*(e*B[0][n]-B[1][n]/e)/den).box()
for n in sorted(A):
    lo,hi=A[n];assert hi-lo<=Q(2,10**12)
    print(n,lo,hi)

out=Path(__file__).with_name('modular_coefficients.json')
encoded=json.dumps({str(n):[str(x) for x in A[n]] for n in sorted(A)},indent=2)+'\n'
if out.exists():
    old={int(n):tuple(map(Q,v)) for n,v in json.loads(out.read_text()).items()}
    assert all(max(A[n][0],old[n][0])<=min(A[n][1],old[n][1]) for n in A)
    print('PASS: independent integer intervals agree with the existing coefficient table')
out.write_text(encoded)
print('PASS: exact integer-interval modular Fourier certificate; all Taylor tails and alias bounds checked')
