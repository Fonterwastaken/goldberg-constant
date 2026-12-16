"""Exact rational G1 analytic logarithmic derivative certificate.
See PROOF.md for the analytic hypotheses. Python standard library only.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
from collections import defaultdict
A={int(n):tuple(map(Q,v)) for n,v in json.loads(Path(__file__).with_name('modular_coefficients.json').read_text()).items()}
NA,NU,NK,NP=16,12,24,12
assert set(A)==set(range(-NA,NA+1))
assert all(a<=b for a,b in A.values())
p,P=Q(3141592653589793,10**15),Q(3141592653589794,10**15)
R=Q(159688,10**6);r0=Q(51,2000);E=Q(15359,100000);Ucap=Q(76,100);sigma=Q(263,100);q=Q(82,1000);b=Q(47,100);M=1500
assert R*R>r0 and R<Q(1,2)
def mul(x,y):
    z=[a*b for a in x for b in y]; return min(z),max(z)
def scl(x,c): return mul(x,(c,c))
def absolute(x): return max(abs(x[0]),abs(x[1]))
def ceilq(x): return -((-x.numerator)//x.denominator)
def roundup(x,scale=10**15):return Q(ceilq(x*scale),scale)
def rounddown(x,scale=10**15):return Q((x*scale).numerator//(x*scale).denominator,scale)
def exp_bounds(x,n=24):
    if x<0:
        l,h=exp_bounds(-x,n);return 1/h,1/l
    assert x<=16
    t=x/16;s=sum((t**j/factorial(j) for j in range(n+1)),Q(0))
    return s**16,(s+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16
def atan_bounds(x,n=48):
    l=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n)),Q(0));return l,l+x**(2*n+1)/(2*n+1)
a0,a1=atan_bounds(Q(1,2));b0,b1=atan_bounds(Q(1,3))
assert p<4*(a0+b0)<4*(a1+b1)<P
L=Q(3525494348,10**9);x=L/2
c=sum((x**(2*j)/factorial(2*j) for j in range(21)),Q(0))
assert c+x**42/factorial(42)/(1-x*x/Q(43*44))<3
loglo=Q(366907,100000)
assert exp_bounds(loglo)[1]<1/r0
assert P/(2*L)-loglo/(4*P)<E
assert exp_bounds(2*P*E)[1]<sigma
assert q*sigma*exp_bounds(Ucap)[1]<b
uc=4*P*(2*E)*(R/(1-R)+R**3/(1-R**3))/(1-R**4)
assert uc<Ucap
utail=4*P*(2*E)*(R**(NU+1)/(1-R)+R**(3*(NU+1))/(1-R**3))/(1-R**4)
EA=2*M*b**(NA+1)/(1-b)
EU=utail*(2+2*M*b/(1-b)**2)
EK=Q(0)
for n in A:
    if n:
        x=abs(n)*Ucap
        EK+=absolute(A[n])*sigma**abs(n)*x**(NK+1)/factorial(NK+1)/(1-x/(NK+2))
err=roundup(EA+EU+EK)
assert err<Q(1,50)
assert absolute(A[0])+4*P*E+2*Ucap+2*M*b/(1-b)<3000
# j R^j decreases for j>=1 since R<1/2.
postail=3000*(NP+1)*R**(NP+1)
S=10**60

def conv_step(v,u,k):
    raw=defaultdict(int)
    for i,vi in v.items():
        if vi:
            for j,uj in u.items():
                if uj:raw[i+j]+=vi*uj
    d=S*k
    return {i:(v+d-1)//d for i,v in raw.items()}

def bound_box(tlo,thi):
    assert -E<=tlo<=thi<=E
    ex=scl(mul((p,P),(tlo,thi)),-2)
    sl=rounddown(exp_bounds(ex[0])[0]);sh=roundup(exp_bounds(ex[1])[1]);assert 0<sl<=sh
    plus,minus=E-tlo,E+thi
    U={}
    for n in range(1,NU+1):
        den=1-R**(4*n)
        U[n]=ceilq(S*4*P*(minus*R**n+plus*R**(3*n))/den)
        U[-n]=ceilq(S*4*P*(plus*R**n+minus*R**(3*n))/den)
    ap={n:absolute(A[n])*(sh**n if n>0 else sl**n) for n in A if n}
    pos=sum((n*ap[n]*R**n for n in range(1,NA+1)),Q(0))+R*err+postail
    v={0:S}
    for k in range(1,NK+1):
        v=conv_step(v,U,k)
        for j in range(1,NP+1):
            z=2*Q(v.get(j,0),S) if k==1 else Q(0)
            for n in ap:
                val=v.get(j-n,0)
                if val:z+=ap[n]*abs(n)**k*Q(val,S)
            pos+=j*z*R**j
    return pos
if __name__=='__main__':
    N=64;best=Q(0)
    for i in range(N):
        v=bound_box(-E+2*E*i/N,-E+2*E*(i+1)/N)
        best=max(best,v)
        assert v<Q(3,5),(i,float(v))
    print('PASS: all',N,'closed t intervals: r0 |H\'/H| < 3/5; maximum upper bound',roundup(best,10**6))
    print('PASS: omitted Fourier/Wiener/Taylor l1 error <',roundup(err,10**9))
