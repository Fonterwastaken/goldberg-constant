"""R55S: four-box G8 certificate using Bessel projection and negative moment refinement.
The analytic input connection remains a separate proof obligation.
"""
from fractions import Fraction as Q
from math import factorial
from cert_extra import I,C,PI,sqrt,exp,log,sin,cos,cexp
p=PI; R=Q(159688,10**6); r=Q(51,2000)
L=2*log(5+sqrt(24)); a=sqrt(Q(3,2))
E=Q(5063,100000); U=Q(26,100); sig=Q(1376,1000); q0=Q(208,1000); b=Q(38,100); M=640
Yenv=Q(1,4); Y=Q(1,20); qa=Q(29,100); qs=Q(56,100)
N=32; K=16; J=6
assert R*R>r and R<Q(1,2)
assert (2*a*cos(L*I(Yenv))/12).lo()>Q(67,1000)
assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<16
assert (p*I(max(16,Q(1000,67)))+log(128)).hi()<300
assert exp(-2*p*I(Yenv)).hi()<q0 and Q(600)/(1-q0*q0)<M
assert (I(q0)*exp(2*p*I(Y))).hi()<qa
assert (p/(2*L)-log(1/r)/(4*p)).hi()<E
assert exp(2*p*I(E)).hi()<sig
assert q0*sig*exp(U).hi()<b
assert (8*p*I(E)*(I(R)/(1-R)+I(R**3)/(1-R**3))/(1-R**4)).hi()<U
alias=2*M*qa**(N-K)/(1-qa**N)
e2=qs**((J+1)*(J+2))/(1-qs**(2*J+4))
e3=2*qs**((J+1)**2)/(1-qs**(2*J+3))
def cpow(q,n):
    z=C(1)
    while n:
        if n%2:z=z*q
        n//=2
        if n:q=q*q
    return z
def inflate(z,e):return C(z.r.inflate(e),z.i.inflate(e))
def logabs(x,y):
    t=C(0,1)*cexp(C(L*I(x),L*I(y)))
    tau=2+C(a)*(t-1)/(1+t)
    q=cexp(C(0,p)*tau)
    assert q.abs2().hi()<qs**2
    s2=C(1);s3=C(1)
    for j in range(1,J+1):
        s2+=cpow(q,j*(j+1));s3+=2*cpow(q,j*j)
    s2=inflate(s2,e2);s3=inflate(s3,e3)
    return log(16)-p*tau.i+2*log(s2.abs2())-2*log(s3.abs2())
B=[]
for y in (Y,-Y):
    sums=[I(0) for _ in range(K+1)]
    for i in range(N//2+1):
        x=Q(i,N);v=logabs(x,y);weight=1 if i in (0,N//2) else 2
        for j in range(K+1):sums[j]+=weight*v*cos(2*p*j*I(x))
    B.append([(v/N).inflate(alias) for v in sums])
A={0:((B[0][0]+B[1][0])/2).box()}
for j in range(1,K+1):
    e=exp(2*p*j*I(Y));den=e**2-e**(-2)
    A[j]=(2*(e*B[1][j]-B[0][j]/e)/den).box()
    A[-j]=(2*(e*B[0][j]-B[1][j]/e)/den).box()
for n in A:
    if n:
        v=M*q0**abs(n);lo,hi=A[n];A[n]=max(lo,-v),min(hi,v)
        assert A[n][0]<=A[n][1]
def interval(box):return I.raw(I(box[0]).l,I(box[1]).h)
aI={n:interval(v) for n,v in A.items()}
S=10**12
def ceilq(x):return -((-x.numerator)//x.denominator)
def absI(v):return Q(v.absmax(),10**42)
NA=10; NU=6; NK=10; NP=8; NB=4
W={n:absI(v)*sig**abs(n)*exp(abs(n)*U).hi() for n,v in aI.items() if n}
EA=sum(w for n,w in W.items() if abs(n)>NA)+2*M*b**(K+1)/(1-b)
utail=8*p.hi()*E*(R**(NU+1)/(1-R)+R**(3*(NU+1))/(1-R**3))/(1-R**4)
EU=utail*(3+sum(abs(n)*w for n,w in W.items())+2*M*b**(K+1)*(K+1-K*b)/(1-b)**2)
EK=sum(absI(aI[n])*sig**abs(n)*(abs(n)*U)**(NK+1)/factorial(NK+1)/(1-abs(n)*U/(NK+2)) for n in W if abs(n)<=NA)
err=EA+EU+EK
poly=3*U+sum(W.values())
assert err<Q(1,100)
assert exp(Q(349,300)).hi()<(1+r)/(2*R)
cd=lambda a,d:(a+d-1)//d
def D(n,k):return I(3 if k==1 else 0) if n==0 else (aI[n]*n**k if abs(n)<=NA else I(0))
C0=aI[0]-aI[1]*aI[-1]/3
Dabs={(n,k):absI(D(n,k)) for n in range(-NA,NA+1) for k in range(1,NK+1)}
Kabs={(n,k):absI(D(n,k)-aI[1]*D(n-1,k)/3) for n in range(-NA,NA+2) for k in range(1,NK+1)}
maxval=Q(-100)
for i in range(NB):
    tlo=-E+2*E*i/NB;thi=-E+2*E*(i+1)/NB
    sp=exp(-2*p*I.raw(I(tlo).l,I(thi).h));sl,sh=sp.lo(),sp.hi()
    ub={0:0};plus,minus=E-tlo,E+thi
    for n in range(1,NU+1):
        den=1-R**(4*n)
        ub[n]=ceilq(S*4*p.hi()*(minus*R**n+plus*R**(3*n))/den)
        ub[-n]=ceilq(S*4*p.hi()*(plus*R**n+minus*R**(3*n))/den)
    sm={n:sh**n if n>=0 else sl**n for n in range(-NA,NA+2)}
    c=absI(aI[1])*sh/3
    cap=(C0-6*p*I.raw(I(tlo).l,I(thi).h)).hi()+3*R*c+sqrt(1/(1-R*R)+c*c).hi()*err
    cap+=sum(absI(aI[n])*sm[n]*R**n for n in range(1,min(NA,NP)+1))
    cap+=poly*R**(NP+1)/(1-R)+3*(r+r*r/(2*(1-r)))
    dv={(n,k):ceilq(S*Dabs[n,k]*sm[n]) for n,k in Dabs}
    kv={(n,k):ceilq(S*Kabs[n,k]*sm[n]) for n,k in Kabs}
    rw=[ceilq(S*R**j) for j in range(1,NP+1)]
    v={0:S};total=ceilq(S*cap)
    for k in range(1,NK+1):
        v={j:cd(sum(ub[n]*v.get(j-n,0) for n in range(-NU,NU+1)),S*k) for j in range(-NU*k,NU*k+1)}
        total+=sum(cd(kv[n,k]*v.get(-n,0),S) for n in range(-NA,NA+2))
        for j in range(1,NP+1):
            cval=sum(cd(dv[n,k]*v.get(j-n,0),S) for n in range(-NA,NA+1))
            total+=cd(cval*rw[j-1],S)
    value=Q(total,S);maxval=max(maxval,value)
    assert value<Q(349,100),(i,total)
    assert total==[3488124023610,2879427554397,2347962032519,1889303390939][i]
assert ceilq(maxval*10**6)==3488125
print('PASS: G8',2*(N//2+1),'theta samples;',NB,'boxes; upper <=',Q(ceilq(maxval*10**6),10**6),'<3.49')
