"""R108: signed target bounds from live DFT, with dependence preserved.
Exact rational regression, not analytic or Lean acceptance.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import re
root=Path(__file__).resolve().parents[1]
src=(root/'research/numerics/DFT65_32.lean').read_text()
def arr(name):
    p=src.split('def '+name+' ',1)[1].split('\ndef ',1)[0]
    return [[int(x) for x in a.split(',')] for a in re.findall(r'\[(-?\d+(?:,-?\d+)*)\]',p)][::-1]
lo,hi=arr('lowerQ'),arr('upperQ')
S=10**12
E=Q(5063,100000)
pL,pU=Q(314159265358979323846,10**20),Q(314159265358979323847,10**20)
def box(x):return (Q(x),Q(x))
def mult(a,b):
    v=[x*y for x in a for y in b]
    return min(v),max(v)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def mag(a):return max(map(abs,a))
def A(n):
    s,j=int(n<0),abs(n)
    l,h=Q(lo[s][j],S),Q(hi[s][j],S)
    if n:
        v=640*Q(208,1000)**j
        l,h=max(l,-v),min(h,v)
    assert l<=h
    return l,h
def D(n,k):
    if n==0:return box(3 if k==1 else 0)
    if abs(n)>10:return box(0)
    return mult(A(n),box(n**k))
def K(n,k):
    if n==1 and k==1:return box(0)
    return sub(D(n,k),mult(mult(A(1),box(Q(1,3))),D(n-1,k)))
def exp_bounds(x,N):
    assert abs(x)<=4
    if x<0:
        l,h=exp_bounds(-x,N)
        return 1/h,1/l
    y=x/4
    p=sum(y**j/factorial(j) for j in range(N))
    t=y**N*Q(N+1,N)/factorial(N)
    return p**4,(p+t)**4
def ceil(x):return -((-x.numerator)//x.denominator)
count={'D':0,'K':0,'stableD':0,'stableK':0,'zero':0,'endpoint':0}
max_extra=0
for i in range(4):
    l,h=E*Q(i-2,2),E*Q(i-1,2)
    for n in range(-10,12):
        x=-2*n*(l if n>=0 else h)
        xl=x*(pL if x>=0 else pU)
        xu=x*(pU if x>=0 else pL)
        u=exp_bounds(xu,16)[1]
        lower=exp_bounds(xl,32)[0]
        upper=exp_bounds(xu,32)[1]
        for k in range(1,11):
            for name,b in [('D',D(n,k)),('K',K(n,k))]:
                if name=='D' and n==11:continue
                v=mag(b)*S
                cap,ref,low=ceil(v*u),ceil(v*upper),ceil(v*lower)
                assert low<=ref<=cap
                count[name]+=1
                count['stable'+name]+=cap==low
                max_extra=max(max_extra,cap-low)
                if name=='K' and n==1 and k==1:
                    assert cap==0
                    count['zero']+=1
                if name=='K' and n==11:
                    assert cap>0
                    count['endpoint']+=1
assert count=={'D':840,'K':880,'stableD':838,'stableK':874,'zero':4,'endpoint':40},count
assert max_extra<=6,max_extra
print('PASS R108: signed target boxes',count,'max excess in scaled units',max_extra)
