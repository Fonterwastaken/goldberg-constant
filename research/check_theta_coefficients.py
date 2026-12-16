"""R31: regenerate modular Fourier enclosures directly from theta series.
Uses the existing outward-rounded integer interval primitives, not the
product formula. Compare with the original product certificates in CI.
"""
from pathlib import Path
import sys
import json
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'round'))
from cert_extra import I,C,PI,sqrt,exp,log,sin,cos,cexp

# m,n,half trace,axis center,axis radius squared, envelope height,
# Im lower/upper, Fourier envelope M,q, sample q, sample alias q
profiles=[
(2,1,3,2,Q(2),Q(2,5),Q(55,1000),120,1500,Q(82,1000),Q(35,100),Q(113,1000)),
(3,2,5,2,Q(3,2),Q(1,4),Q(67,1000),16,640,Q(208,1000),Q(56,100),Q(29,100)),
(3,1,5,3,Q(6),Q(1,4),Q(137,1000),31,640,Q(208,1000),Q(30,100),Q(29,100)),
(4,1,7,4,Q(12),Q(1,5),Q(7,100),27,660,Q(285,1000),Q(65,100),Q(40,100)),
(4,3,7,2,Q(4,3),Q(1,5),Q(7,100),27,660,Q(285,1000),Q(65,100),Q(40,100))]
p=PI
# Exact scalar majorants in the standard modular fundamental domain.
assert exp(-p*sqrt(3)/2).hi()<Q(1,14)
assert 16*(Q(194,195)/Q(15,13))**4>8
assert 16*(Q(196,195)/Q(11,13))**4<32
assert (Q(11,15))**4>Q(1,4)
assert (Q(15,11))**4<4

def cpow(q,n):
    z=C(1)
    while n:
        if n%2: z=z*q
        n//=2
        if n: q=q*q
    return z

def inflate(z,e):
    return C(z.r.inflate(e),z.i.inflate(e))

def certify(profile):
    m,n,k,center,a2,Yenv,imlo,imhi,M,q0,qs,qa=profile
    L=2*log(k+sqrt(k*k-1));a=sqrt(a2)
    assert (2*a*cos(L*I(Yenv))/(2*k+2)).lo()>imlo
    assert (2*a/(2-2*sin(L*I(Yenv)))).hi()<imhi
    Benv=700 if m==2 else 300
    # Reduction to fundamental domain raises Im to at most max(Im,1/Im).
    assert (p*I(max(imhi,1/imlo))+log(128)+2*m*p*I(Yenv)).hi()<Benv
    assert exp(-2*p*I(Yenv)).hi()<q0
    assert Q(2*Benv)/(1-q0*q0)<M
    Y=Q(1,20);N=128;K=16;J=12
    assert (I(q0)*exp(2*p*I(Y))).hi()<qa
    alias=2*M*qa**(N-K)/(1-qa**N)
    assert alias<Q(1,10**40)
    e3=2*qs**((J+1)**2)/(1-qs**(2*J+3))
    e2=qs**((J+1)*(J+2))/(1-qs**(2*J+4))
    assert e2+e3<Q(1,10**30)
    def logabs(x,y):
        t=C(0,1)*cexp(C(L*I(x),L*I(y)))
        tau=center+C(a)*(t-1)/(1+t)
        q=cexp(C(0,p)*tau)
        assert q.abs2().hi()<qs*qs
        s2=C(1);s3=C(1)
        for j in range(1,J+1):
            s2+=cpow(q,j*(j+1))
            s3+=2*cpow(q,j*j)
        s2=inflate(s2,e2);s3=inflate(s3,e3)
        return log(16)-p*tau.i+2*log(s2.abs2())-2*log(s3.abs2())
    B=[]
    for y in (Y,-Y):
        sums=[I(0) for _ in range(K+1)]
        for j in range(N):
            x=Q(j,N)-Q(1,2);v=logabs(x,y)
            cs=cos(2*p*I(x));c0,c1=I(1),cs
            sums[0]+=v;sums[1]+=v*c1
            for i in range(2,K+1):
                c0,c1=c1,2*cs*c1-c0;sums[i]+=v*c1
        B.append([(v/N).inflate(alias) for v in sums])
    A={0:((B[0][0]+B[1][0])/2).box()}
    for j in range(1,K+1):
        e=exp(2*p*j*I(Y));den=e**2-e**(-2)
        A[j]=(2*(e*B[1][j]-B[0][j]/e)/den).box()
        A[-j]=(2*(e*B[0][j]-B[1][j]/e)/den).box()
    assert all(hi-lo<=Q(2,10**12) for lo,hi in A.values())
    return A

def read_table(path):
    return {int(n):tuple(map(Q,v)) for n,v in json.loads(path.read_text()).items()}

if __name__=='__main__':
    g8path=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp/g8-jensen/modular_coefficients.json')
    old={(2,1):read_table(HERE/'G1/modular_coefficients.json'),
         (3,2):read_table(g8path)}
    extra=json.loads((HERE/'round/extra_coefficients.json').read_text())
    for key,table in extra.items():
        old[tuple(map(int,key.split(','))) ]={int(n):tuple(map(Q,v)) for n,v in table.items()}
    for profile in profiles:
        key=profile[:2];A=certify(profile)
        assert set(A)==set(old[key])
        for j,(lo,hi) in A.items():
            l,h=old[key][j]
            assert max(lo,l)<=min(hi,h),(key,j,(lo,hi),(l,h))
        print('PASS theta vs product coefficient enclosures',key,'33 modes',flush=True)
