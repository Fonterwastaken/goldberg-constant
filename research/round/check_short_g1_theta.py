"""Short exact G1 sample and derivative replay using the R50 theta method.
Analytic envelope, alias and source lift premises remain external to Python.
"""
from fractions import Fraction as Q
from math import factorial
from cert_extra import I,C,PI,sqrt,exp,log,sin,cos,cexp
p=PI; R=Q(159688,10**6); r=Q(51,2000)
L=2*log(3+sqrt(8)); a=sqrt(2)
E=Q(15359,100000); U=Q(76,100); sig=Q(263,100); q0=Q(82,1000); b=Q(47,100); M=1500
Yenv=Q(2,5); Y=Q(1,20); qa=Q(113,1000); qs=Q(35,100)
N=32; K=16; J=5
assert R*R>r and R<Q(1,2)
assert (2*a*cos(L*I(Yenv))/8).lo()>Q(55,1000)
assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<120
assert (p*I(120)+log(128)).hi()<700
assert exp(-2*p*I(Yenv)).hi()<q0 and Q(1400)/(1-q0*q0)<M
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
S=10**9
def ceilq(x):return -((-x.numerator)//x.denominator)
absA={n:min(Q(ceilq(max(map(abs,A[n]))*10**12),10**12),M*q0**abs(n)) for n in A if n}
weights={n:v*sig**abs(n)*exp(abs(n)*U).hi() for n,v in absA.items()}
Wtail=2*M*b**(K+1)/(1-b)
Ltail=2*M*b**(K+1)*(K+1-K*b)/(1-b)**2
Lip=2+sum(abs(n)*weights[n] for n in weights)+Ltail
NA,NU,NK,NP=4,3,8,6
EA=sum(v for n,v in weights.items() if abs(n)>NA)+Wtail
utail=8*p.hi()*E*(R**(NU+1)/(1-R)+R**(3*(NU+1))/(1-R**3))/(1-R**4)
EU=utail*Lip
EK=sum(absA[n]*sig**abs(n)*(abs(n)*U)**(NK+1)/factorial(NK+1)/(1-abs(n)*U/(NK+2)) for n in absA if abs(n)<=NA)
err=EA+EU+EK
# Constant term does not contribute to any positive coefficient.
poly=2*U+sum(weights.values())
assert err<Q(1,2) and poly<30
weighted=err*R/(1-R)**2+poly*R**(NP+1)*((NP+1)-NP*R)/(1-R)**2
cd=lambda a,d:(a+d-1)//d
jweights=[ceilq(S*j*R**j) for j in range(1,NP+1)]
outputs=[]
for i in range(4):
    tlo=-E+2*E*i/4;thi=-E+2*E*(i+1)/4
    sp=exp(-2*p*I.raw(I(tlo).l,I(thi).h));sl,sh=sp.lo(),sp.hi()
    ub={0:0};ap={0:0}
    plus,minus=E-tlo,E+thi
    for n in range(1,NU+1):
        den=1-R**(4*n)
        ub[n]=ceilq(S*4*p.hi()*(minus*R**n+plus*R**(3*n))/den)
        ub[-n]=ceilq(S*4*p.hi()*(plus*R**n+minus*R**(3*n))/den)
    for n in absA:
        if abs(n)<=NA:ap[n]=ceilq(S*absA[n]*(sh**n if n>0 else sl**n))
    v={0:S};total=ceilq(S*weighted)+sum(cd(ap[n]*jweights[n-1],S) for n in range(1,NA+1))
    for k in range(1,NK+1):
        v={j:cd(sum(ub[n]*v.get(j-n,0) for n in range(-NU,NU+1)),S*k) for j in range(-NU*NK,NU*NK+1)}
        for j in range(1,NP+1):
            c=(2*v.get(j,0) if k==1 else 0)+sum(cd(ap[n]*abs(n)**k*v.get(j-n,0),S) for n in range(-NA,NA+1))
            total+=cd(c*jweights[j-1],S)
    outputs.append(total)
    assert total < 820000000,(i,total)
    print('box',i,'upper',total,'/10^9')
assert outputs == [819357251,597968795,543248778,655285563]
print('PASS: G1',2*(N//2+1),'theta samples;',K*2+1,'modes; uniform cap < .82 < .99')
print('tail budget <=',Q(ceilq(weighted*S),S),'uniform error <=',Q(ceilq(err*S),S))
