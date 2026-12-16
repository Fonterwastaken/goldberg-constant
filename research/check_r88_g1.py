"""R88: conservative G1 certificate using the CURRENT Lean DFT65_21 endpoints.
No floats in acceptance; no analytic hypothesis is certified by this script.
Reuse the existing seven-mode convolution instead of requiring a new one.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re
S=10**9; E=Q(15359,100000); R=Q(159688,10**6); U=Q(76,100)
sig=Q(263,100); M=1500; q0=Q(82,1000); b=Q(47,100); r=Q(51,2000)
PIlo=Q(3141592653589793,10**15); PIhi=PIlo+Q(1,10**15)
def atan_bounds(x):
    a=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(80)),Q(0))
    return a,a+x**161/161
lo1,hi1=atan_bounds(Q(1,2));lo2,hi2=atan_bounds(Q(1,3))
assert PIlo<4*(lo1+lo2)<4*(hi1+hi2)<PIhi
def exp_upper(x):
    if x<0:return 1/exp_lower(-x)
    n=32
    assert x<n+2
    return exp_lower(x)+x**(n+1)/factorial(n+1)/(1-x/(n+2))
def exp_lower(x):
    if x<0:return 1/exp_upper(-x)
    return sum((x**j/factorial(j) for j in range(33)),Q(0))
def loglo(x):
    assert x>=1
    t=(x-1)/(x+1)
    return 2*sum((t**(2*j+1)/(2*j+1) for j in range(256)),Q(0))
def ceilq(x):return -((-x.numerator)//x.denominator)
a=Q(2828427124746190,10**15)
assert a*a<8 and R**2>r and R<1
assert PIhi/(4*loglo(3+a))-loglo(1/r)/(4*PIhi)<E
assert 8*PIhi*E*(R/(1-R)+R**3/(1-R**3))/(1-R**4)<U
assert exp_upper(2*PIhi*E)<sig
assert q0*sig*exp_upper(U)<b
assert R**2*(1+R**2)/(1-R**2)**3<Q(17,100)**2
# Parse the actual Lean intervals. No separately maintained copies.
root=Path(__file__).resolve().parents[1]
src=(root/'research/numerics/DFT65_21.lean').read_text()
def arrays(name):
    part=src.split('def '+name+' ',1)[1].split('\ndef ',1)[0].split('\nprivate def ',1)[0]
    rows=[[int(x) for x in a.split(',')] for a in re.findall(r'\[(-?\d+(?:,-?\d+)*)\]',part)]
    assert len(rows)==2 and all(len(row)==17 for row in rows)
    return rows
loN,loP=arrays('lowerQ'); hiN,hiP=arrays('upperQ')
A={}
for n in range(1,17):
    for j,lo,hi in [(n,loP,hiP),(-n,loN,hiN)]:
        A[j]=min(Q(max(abs(lo[n]),abs(hi[n])),10**12),M*q0**n)
W={n:A[n]*sig**abs(n)*Q(ceilq(exp_upper(abs(n)*U)*10**12),10**12) for n in A}
EA=sum(v for n,v in W.items() if abs(n)>4)+2*M*b**17/(1-b)
utail=8*PIhi*E*(R**4/(1-R)+R**12/(1-R**3))/(1-R**4)
EU=utail*(2+sum(abs(n)*v for n,v in W.items())+2*M*b**17*(17-16*b)/(1-b)**2)
EK=sum(A[n]*sig**abs(n)*(abs(n)*U)**9/factorial(9)/(1-abs(n)*U/10) for n in A if abs(n)<=4)
err=EA+EU+EK; poly=2*U+sum(W.values())
weighted=err*Q(17,100)+poly*R**7*(7-6*R)/(1-R)**2
assert err<Q(533,1000) and poly<18 and weighted<Q(91,1000)
cd=lambda a,d:(a+d-1)//d
jweights=[ceilq(S*j*R**j) for j in range(1,7)]
outs=[];boxesA=[];boxesU=[]
for i in range(4):
    tlo=-E+2*E*i/4;thi=-E+2*E*(i+1)/4
    def expside(t,n):
        x=-2*t*n; p=PIhi if x>=0 else PIlo
        return exp_upper(x*p)
    ub={0:0};ap={0:0}
    for n in range(1,4):
        den=1-R**(4*n);plus,minus=E-tlo,E+thi
        ub[n]=ceilq(S*4*PIhi*(minus*R**n+plus*R**(3*n))/den)
        ub[-n]=ceilq(S*4*PIhi*(plus*R**n+minus*R**(3*n))/den)
    for n in A:
        if abs(n)<=4:ap[n]=ceilq(S*A[n]*expside(tlo if n>0 else thi,n))
    boxesU.append([ub[n] for n in range(-3,4)])
    boxesA.append([ap[n] for n in range(-4,5)])
    v={0:S};total=91000000+sum(cd(ap[n]*jweights[n-1],S) for n in range(1,5))
    for k in range(1,9):
        v={j:cd(sum(ub[n]*v.get(j-n,0) for n in range(-3,4)),S*k) for j in range(-24,25)}
        for j in range(1,7):
            c=(2*v.get(j,0) if k==1 else 0)+sum(cd(ap[n]*abs(n)**k*v.get(j-n,0),S) for n in range(-4,5))
            total+=cd(c*jweights[j-1],S)
    assert total<810000000
    outs.append(total)
assert outs==[803012636,581624176,526904158,638940946],outs
assert boxesA==[[27553,773583,25234434,541967504,0,2304819608,456374061,59497362,9011727],
 [189833,3289807,66237312,878067316,0,1422598596,173864864,13990526,1307946],
 [1307946,13990526,173864864,1422598596,0,878067316,66237312,3289807,189833],
 [9011727,59497362,456374061,2304819608,0,541967504,25234434,773583,27553]]
# Compare against the actual fixed recurrence and input arrays in Lean.
tab=(root/'Goldberg/R24ShortCertificate.lean').read_text()
us=tab.split('def boxU ',1)[1].split('def boxA ',1)[0]
assert boxesU==[[int(x) for x in a.split(',')] for a in re.findall(r'\[(\d+(?:,\d+)*)\]',us)]
assert jweights==[159688000,51000515,12216256,2601053,519197,99492]
new=(root/'Goldberg/R88G1Table.lean').read_text()
part=new.split('def r88_boxA ',1)[1].split('theorem ',1)[0]
assert boxesA==[[int(x) for x in a.split(',')] for a in re.findall(r'\[(\d+(?:,\d+)*)\]',part)]
print("PASS: actual DFT endpoints -> corrected G1 table",outs,"/ 10^9; strict cap .81")
