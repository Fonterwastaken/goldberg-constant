"""R74: independent exact replay of the *Lean* DFT tables and projections.

Reads the actual source tables, checks midpoint errors against R65 BOXES,
and recomputes all 66 signed inverse bounds with outward rational intervals.
Analytic identification of B and A is NOT asserted by this script.
"""
from pathlib import Path
import re
from fractions import Fraction as Q
from math import factorial
from cert_extra import I, PI, cos, exp, sqrt
from r65_point_boxes import BOXES
ROOT=Path(__file__).resolve().parents[2]

def arrays(src,name):
    part=src.split('def '+name+' ',1)[1].split('\ndef ',1)[0]
    return [[int(x) for x in a.split(',')] for a in re.findall(r'\[(-?\d+(?:,-?\d+)*)\]',part)]

def coeff(profile):
    src=(ROOT/'research/numerics'/f'DFT65_{profile}.lean').read_text()
    P,CN,LOW,UP=[arrays(src,k)[::-1] for k in ('lo','centerNum','lowerQ','upperQ')]
    COS,=arrays(src,'cosNum')
    assert len(COS)==32
    for k,v in enumerate(COS):
        z=cos(PI*k/16)
        assert Q(v-1,10**12)<=z.lo() and z.hi()<=Q(v+1,10**12)
    sample_err=Q(1 if profile==21 else 3,2*10**10)
    dft_err=Q(60 if profile==21 else 160,10**12)
    assert sample_err+Q(7,10**12)<=dft_err
    for side in range(2):
        for i,v in enumerate(P[side]):
            lo,hi=BOXES[profile][side][i]
            mid=Q(2*v+1,2*10**10)
            assert v==lo and abs(mid)<=7
            assert mid-sample_err<=Q(lo,10**10)<=Q(hi,10**10)<=mid+sample_err
    err=Q(64 if profile==21 else 3203316,10**12)
    qa,M=(Q(113,1000),1500) if profile==21 else (Q(29,100),640)
    assert 2*M*qa**16/(1-qa**32)+dft_err<err
    B=[[sum(Q((1 if i in (0,16) else 2)*(2*v+1)*COS[n*i%32],2*10**10*10**12*32) for i,v in enumerate(a)) for n in range(17)] for a in P]
    assert all(B[s][n]==Q(CN[s][n],640000000000000000000000) for s in range(2) for n in range(17))
    A={0:(Q(LOW[0][0],10**12),Q(UP[0][0],10**12))}
    m=(B[0][0]+B[1][0])/2
    assert A[0][0]<=m-err and m+err<=A[0][1]
    for n in range(1,17):
        q=exp(-PI*n/10)
        inv=lambda p,m:2*(q*m-q**3*p)/(1-q**4)
        for side in range(2):
            p,m=B[side][n],B[1-side][n]
            lo,hi=Q(LOW[side][n],10**12),Q(UP[side][n],10**12)
            assert lo<=inv(p+err,m-err).lo()
            assert inv(p-err,m+err).hi()<=hi
            A[n*(-1 if side else 1)]=(lo,hi)
    print('PASS: actual source DFT tables, profile',profile,'33 signed boxes')
    return A

def projection(profile):
    p=PI; R=Q(159688,10**6);r=Q(51,2000);K=16
    if profile==21:E,U,sig,q0,b,M,NA,NU,NK,NP,S=Q(15359,100000),Q(76,100),Q(263,100),Q(82,1000),Q(47,100),1500,4,4,8,6,10**9
    else:E,U,sig,q0,b,M,NA,NU,NK,NP,S=Q(5063,100000),Q(26,100),Q(1376,1000),Q(208,1000),Q(38,100),640,10,6,10,8,10**12
    A=coeff(profile)
    for n in A:
        if n:
            v=M*q0**abs(n);lo,hi=A[n];A[n]=max(lo,-v),min(hi,v);assert A[n][0]<=A[n][1]
    aI={n:I.raw(I(v[0]).l,I(v[1]).h) for n,v in A.items()}
    absI=lambda v:Q(v.absmax(),10**42)
    ceilq=lambda x:-((-x.numerator)//x.denominator)
    absA={n:absI(v) for n,v in aI.items() if n}
    if profile==21:absA={n:min(Q(ceilq(v*10**12),10**12),M*q0**abs(n)) for n,v in absA.items()}
    W={n:v*sig**abs(n)*exp(abs(n)*U).hi() for n,v in absA.items()}
    mass=2 if profile==21 else 3
    EA=sum(v for n,v in W.items() if abs(n)>NA)+2*M*b**(K+1)/(1-b)
    utail=8*p.hi()*E*(R**(NU+1)/(1-R)+R**(3*(NU+1))/(1-R**3))/(1-R**4)
    EU=utail*(mass+sum(abs(n)*v for n,v in W.items())+2*M*b**(K+1)*(K+1-K*b)/(1-b)**2)
    EK=sum(absA[n]*sig**abs(n)*(abs(n)*U)**(NK+1)/factorial(NK+1)/(1-abs(n)*U/(NK+2)) for n in W if abs(n)<=NA)
    err=EA+EU+EK; poly=mass*U+sum(W.values())
    assert R*R>r and R<Q(1,2)
    assert R**2*(1+R**2)/(1-R**2)**3<Q(17,100)**2
    assert exp(Q(349,300)).hi()<(1+r)/(2*R)
    cd=lambda a,d:(a+d-1)//d
    out=[]; sharp_out=[]
    for i in range(4):
        tlo=-E+2*E*i/4;thi=-E+2*E*(i+1)/4
        sp=exp(-2*p*I.raw(I(tlo).l,I(thi).h));sl,sh=sp.lo(),sp.hi();ub={0:0};plus,minus=E-tlo,E+thi
        for n in range(1,NU+1):
            den=1-R**(4*n)
            ub[n]=ceilq(S*4*p.hi()*(minus*R**n+plus*R**(3*n))/den)
            ub[-n]=ceilq(S*4*p.hi()*(plus*R**n+minus*R**(3*n))/den)
        if profile==21:
            weighted=err*Q(17,100)+poly*R**(NP+1)*((NP+1)-NP*R)/(1-R)**2
            ap={0:0}
            for n in absA:
                if abs(n)<=NA:ap[n]=ceilq(S*absA[n]*(sh**n if n>0 else sl**n))
            jweights=[ceilq(S*j*R**j) for j in range(1,NP+1)]
            v={0:S};total=ceilq(S*weighted)+sum(cd(ap[n]*jweights[n-1],S) for n in range(1,NA+1))
            for k in range(1,NK+1):
                v={j:cd(sum(ub[n]*v.get(j-n,0) for n in range(-NU,NU+1)),S*k) for j in range(-NU*NK,NU*NK+1)}
                for j in range(1,NP+1):
                    c=(2*v.get(j,0) if k==1 else 0)+sum(cd(ap[n]*abs(n)**k*v.get(j-n,0),S) for n in range(-NA,NA+1))
                    total+=cd(c*jweights[j-1],S)
            assert Q(total,S)<Q(4,5)
        else:
            D=lambda n,k:I(3 if k==1 else 0) if n==0 else (aI[n]*n**k if abs(n)<=NA else I(0))
            C0=aI[0]-aI[1]*aI[-1]/3
            Dabs={(n,k):absI(D(n,k)) for n in range(-NA,NA+1) for k in range(1,NK+1)}
            Kabs={(n,k):absI(D(n,k)-aI[1]*D(n-1,k)/3) for n in range(-NA,NA+2) for k in range(1,NK+1)}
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
            assert Q(total,S)<Q(349,100)
            sharp=total-ceilq(S*cap)+ceilq(S*(cap-3*r*r/(2*(1-r))))
            assert Q(sharp,S)<Q(349,100)
            sharp_out.append(sharp)
        out.append(total)
    expected={21:[790715932,569351302,514830752,627478336],32:[3488144083914,2879446125149,2347979447396,1889319923985]}
    assert out==expected[profile],out
    if profile==32:
        assert sharp_out==[3487143186017,2878445227252,2346978549500,1888319026089],sharp_out
        print('PASS: R104 sharper actual-negative-tail conditional projection',sharp_out,'scale',S)
    print('PASS: R74 conditional projection',profile,out,'scale',S)
for profile in (21,32):projection(profile)
