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

# (zero count, one count, half trace, axis center, radius squared)
PROFILES=[(3,1,5,3,Q(6)),(4,1,7,4,Q(12)),(4,3,7,2,Q(4,3))]
p=PI

def certify(m,n,k,center,a2):
    L=2*log(k+sqrt(k*k-1));a=sqrt(a2)
    if k==5:
        Yenv=Q(1,4); imlo=Q(137,1000); imhi=31; qenv=Q(66,100)
        q0=Q(208,1000);M=640
        sample_im=Q(39,100);sample_q=Q(30,100);alias_q=Q(29,100)
    else:
        Yenv=Q(1,5);imlo=Q(7,100);imhi=27;qenv=Q(81,100)
        q0=Q(285,1000);M=660
        sample_im=Q(139,1000);sample_q=Q(65,100);alias_q=Q(40,100)
    assert (2*a*cos(L*I(Yenv))/(2*k+2)).lo()>imlo
    assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<imhi
    assert exp(-p*I(imlo)).hi()<qenv
    assert (log(16)+imhi*p+8*I(qenv)/(1-I(qenv))**2+2*m*p*I(Yenv)).hi()<300
    assert exp(-2*p*I(Yenv)).hi()<q0 and Q(600)/(1-q0*q0)<M
    Y=Q(1,20);N=128;J=160;K=16
    assert (2*a*cos(L*I(Y))/(2*k+2)).lo()>sample_im
    assert exp(-p*I(sample_im)).hi()<sample_q
    ptail=8*sample_q**(J+1)/((1-sample_q)*(1-sample_q**(J+1)))
    assert ptail<Q(1,10**22)
    assert (I(q0)*exp(2*p*I(Y))).hi()<alias_q
    alias=2*M*alias_q**(N-K)/(1-alias_q**N)
    assert alias<Q(1,10**40)
    err=Q(1,10**22)+Q(1,10**40)
    def logabs(x,y):
        t=C(0,1)*cexp(C(L*I(x),L*I(y)))
        tau=center+C(a)*(t-1)/(1+t)
        q=cexp(C(0,p)*tau)
        assert q.abs2().hi()<sample_q*sample_q
        qn=q;v=log(16)-p*tau.i
        for j in range(1,J+1):
            v+=4*((-1)**j)*log((1+qn).abs2())
            qn=qn*q
        return v
    B=[]
    for y in (Y,-Y):
        sums=[I(0) for n in range(K+1)]
        for i in range(N):
            x=Q(i,N)-Q(1,2);v=logabs(x,y)
            cs=cos(2*p*I(x));c0,c1=I(1),cs
            sums[0]+=v;sums[1]+=v*c1
            for j in range(2,K+1):
                c0,c1=c1,2*cs*c1-c0;sums[j]+=v*c1
        B.append([(v/N).inflate(err) for v in sums])
    A={0:((B[0][0]+B[1][0])/2).box()}
    for j in range(1,K+1):
        e=exp(2*p*j*I(Y));den=e**2-e**(-2)
        A[j]=(2*(e*B[1][j]-B[0][j]/e)/den).box()
        A[-j]=(2*(e*B[0][j]-B[1][j]/e)/den).box()
    assert all(hi-lo<=Q(2,10**12) for lo,hi in A.values())
    print('PASS modular coefficient intervals',m,n,'mean',A[0],flush=True)
    return {str(j):[str(x) for x in A[j]] for j in sorted(A)}

if __name__=='__main__':
    result={}
    for args in PROFILES:
        result[f'{args[0]},{args[1]}']=certify(*args)
    Path(__file__).with_name('extra_coefficients.json').write_text(json.dumps(result,indent=2)+'\n')
