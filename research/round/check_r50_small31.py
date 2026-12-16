"""Short (3,1) certificate. Uses original outward-rounded cert_extra primitives.
Classical analytic hypotheses: R21 round reduction and R49 theta envelope.
Does not certify these hypotheses or the interval primitives in Lean.
"""
from fractions import Fraction as Q
from cert_extra import I,C,PI,sqrt,exp,log,sin,cos,cexp
p=PI; r=Q(51,2000); R=Q(159688,10**6)
L=2*log(5+sqrt(24)); a=sqrt(6)
Yenv=Q(1,4); imlo=Q(137,1000); imhi=31
M=640; q0=Q(208,1000); qa=Q(29,100); qs=Q(3,10)
N=20; K=8; J=3; Y=Q(1,20)
assert R*R>r and R<Q(1,2)
assert (2*a*cos(L*I(Yenv))/12).lo()>imlo
assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<imhi
assert (p*I(max(imhi,1/imlo))+log(128)+6*p*I(Yenv)).hi()<300
assert exp(-2*p*I(Yenv)).hi()<q0 and Q(600)/(1-q0*q0)<M
assert (I(q0)*exp(2*p*I(Y))).hi()<qa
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
    tau=3+C(a)*(t-1)/(1+t)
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
    # evenness of log|lambda(T(x+iy))| and periodicity in x
    for i in range(N//2+1):
        x=Q(i,N);v=logabs(x,y);weight=1 if i in (0,N//2) else 2
        for j in range(K+1):sums[j]+=weight*v*cos(2*p*j*I(x))
    B.append([(v/N).inflate(alias) for v in sums])
A={0:((B[0][0]+B[1][0])/2).box()}
for j in range(1,K+1):
    e=exp(2*p*j*I(Y));den=e**2-e**(-2)
    A[j]=(2*(e*B[1][j]-B[0][j]/e)/den).box()
    A[-j]=(2*(e*B[0][j]-B[1][j]/e)/den).box()
E=Q(5063,100000); U=Q(26,100); sig=Q(1376,1000); b=Q(38,100)
assert (p/(2*L)-log(1/r)/(4*p)).hi()<E
assert exp(2*p*I(E)).hi()<sig
assert q0*sig*exp(U).hi()<b
assert (4*p*I(2*E)*(I(R)/(1-R)+I(R**3)/(1-R**3))/(1-R**4)).hi()<U
ab=lambda j:max(map(abs,A[j]))
W=sum(ab(j)*sig**abs(j)*(exp(abs(j)*U).hi()-1) for j in A if j)+2*M*b**(K+1)/(1-b)
pos=sum(ab(j)*sig**j*R**j for j in range(1,K+1))+M*b**(K+1)/(1-b)
cap=A[0][1]+6*p.hi()*E+W+pos+R*(3*U+W)+3*r/(1-r)
assert exp(Q(349,300)).hi()<(1+r)/(2*R)
assert cap<Q(27,10)<Q(349,100)
rounded=-((-cap.numerator*10**6)//cap.denominator)
print('PASS: 22 distinct theta samples; 17 modes; Jensen upper <=',Q(rounded,10**6),' < 27/10 < 349/100')
print('Exact rounded coefficient boxes:',{j:tuple(map(str,a)) for j,a in A.items()})
