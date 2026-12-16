"""Reproduce the small G1 integer certificate. Analytic premises remain in the proof note."""
import check_derivative as c
from fractions import Fraction as Q
from math import factorial
R,E,U,sig,q,b,M,P=c.R,c.E,c.Ucap,c.sigma,c.q,c.b,c.M,c.P
A={n:c.roundup(min(c.absolute(c.A[n]),M*q**abs(n)),10**18) for n in c.A if n}
weights={n:A[n]*sig**abs(n)*c.exp_bounds(abs(n)*U)[1] for n in A}
Wtail=2*M*b**17/(1-b)
Ltail=2*M*b**17*(17-16*b)/(1-b)**2
Lip=2+sum(abs(n)*weights[n] for n in A)+Ltail
NA,NU,NK,NP=4,3,8,6
EA=sum(v for n,v in weights.items() if abs(n)>NA)+Wtail
utail=4*P*(2*E)*(R**(NU+1)/(1-R)+R**(3*(NU+1))/(1-R**3))/(1-R**4)
EU=utail*Lip
EK=sum(A[n]*sig**abs(n)*(abs(n)*U)**(NK+1)/factorial(NK+1)/(1-abs(n)*U/(NK+2)) for n in A if abs(n)<=NA)
assert EA+EU+EK<Q(473,1000)
assert 2*U+c.absolute(c.A[0])+4*P*E+sum(weights.values())<30
assert R*Q(473,1000)+30*(NP+1)*R**(NP+1)<Q(77,1000)
S=10**9;ceil=c.ceilq;cd=lambda a,d:(a+d-1)//d
jweights=[ceil(S*j*R**j) for j in range(1,7)]
assert jweights==[159688000,51000515,12216256,2601053,519197,99492]
expectedU=[
[15718875,98450550,620751027,0,169933730,24672646,3929963],
[11789238,73857915,470478595,0,320206162,49265280,7859601],
[7859601,49265280,320206162,0,470478595,73857915,11789238],
[3929963,24672646,169933730,0,620751027,98450550,15718875]]
expectedA=[
[27553,773583,25234434,541967504,0,2304819607,456374060,59497361,9011725],
[189833,3289807,66237312,878067316,0,1422598596,173864864,13990525,1307946],
[1307946,13990525,173864864,1422598596,0,878067316,66237312,3289807,189833],
[9011725,59497361,456374060,2304819607,0,541967504,25234434,773583,27553]]
expected=[789012631,567624175,512904158,624940943]
for i in range(4):
    tlo=-E+2*E*i/4;thi=-E+2*E*(i+1)/4
    ex=c.scl(c.mul((c.p,c.P),(tlo,thi)),-2)
    sl=c.rounddown(c.exp_bounds(ex[0])[0]);sh=c.roundup(c.exp_bounds(ex[1])[1])
    assert 0<sl<=sh
    plus,minus=E-tlo,E+thi
    ub={0:0}
    for n in range(1,NU+1):
        den=1-R**(4*n)
        ub[n]=ceil(S*4*P*(minus*R**n+plus*R**(3*n))/den)
        ub[-n]=ceil(S*4*P*(plus*R**n+minus*R**(3*n))/den)
    ap={0:0}
    ap.update({n:ceil(S*A[n]*(sh**n if n>0 else sl**n)) for n in A if abs(n)<=NA})
    assert list(ub[n] for n in range(-3,4))==expectedU[i]
    assert list(ap[n] for n in range(-4,5))==expectedA[i]
    v={0:S};pos=77000000+sum(cd(ap[n]*jweights[n-1],S) for n in range(1,NA+1))
    for k in range(1,NK+1):
        v={j:cd(sum(ub[n]*v.get(j-n,0) for n in range(-3,4)),S*k) for j in range(-24,25)}
        for j in range(1,NP+1):
            z=(2*v[j] if k==1 else 0)+sum(cd(ap[n]*abs(n)**k*v.get(j-n,0),S) for n in range(-4,5))
            pos+=cd(z*jweights[j-1],S)
    assert pos==expected[i] and pos<800000000
    print('PASS short G1 box',i,'integer upper',pos,'/ 10^9')
print('PASS: all four boxes give < 4/5; analytic proof of coefficient/series enclosures still required')
