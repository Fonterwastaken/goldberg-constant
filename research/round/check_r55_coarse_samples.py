"""Exact rational replay of the coarse sample table and R51 input boxes.
This is a numerical cross-check, not the kernel proof of the table."""
from fractions import Fraction as Q
import check_r50_small31 as s
from cert_extra import I,PI,sqrt,exp,log,sin,cos
p=PI
rows=[[-69247,-66053,-57469,-45798,-33360,-21756,-11839,-3975,1712,5165,6326],[-33159,-32023,-28709,-23508,-16853,-9215,-1050,7085,14332,19492,21382]]
err=Q(1,10**7)
B=[]
for side,y in enumerate((s.Y,-s.Y)):
    sums=[I(0) for _ in range(9)]
    for i,k in enumerate(rows[side]):
        x=Q(i,20)
        X=-exp(s.L*I(x))*sin(s.L*I(y))
        Y=exp(s.L*I(x))*cos(s.L*I(y))
        D=(1+X)**2+Y**2
        u=3+s.a*((X-1)*(1+X)+Y**2)/D
        v=s.a*(Y*(1+X)-(X-1)*Y)/D
        assert v.lo()>Q(39,100)
        def qr(n):return exp(-p*v)**n*cos(n*p*u)
        def qi(n):return exp(-p*v)**n*sin(n*p*u)
        P2=(1+qr(2)+qr(6)+qr(12))**2+(qi(2)+qi(6)+qi(12))**2
        P3=(1+2*qr(1)+2*qr(4)+2*qr(9))**2+(2*qi(1)+2*qi(4)+2*qi(9))**2
        assert P2.lo()>err and P3.lo()>err
        vlo=log(16)-p*v+2*log(P2-err)-2*log(P3+err)
        vhi=log(16)-p*v+2*log(P2+err)-2*log(P3-err)
        lo,hi=Q(k,10000),Q(k+1,10000)
        assert lo<vlo.lo()<=vhi.hi()<hi
        sample=I.raw(I(lo).l,I(hi).h)
        w=1 if i in (0,10) else 2
        for n in range(9):
            sums[n]+=w*sample*cos(2*p*n*I(x))
    B.append([(v/20).inflate(s.alias) for v in sums])
A={0:((B[0][0]+B[1][0])/2).box()}
for n in range(1,9):
    e=exp(2*p*n*I(s.Y)); den=e**2-e**(-2)
    A[n]=(2*(e*B[1][n]-B[0][n]/e)/den).box()
    A[-n]=(2*(e*B[0][n]-B[1][n]/e)/den).box()
pos=[726,178,15,3,1,1,1,1];neg=[2313,310,31,5,1,1,1,1]
assert A[0][1]<=Q(-17,10)
for n in range(1,9):
    assert max(map(abs,A[n]))<=Q(pos[n-1],1000)
    assert max(map(abs,A[-n]))<=Q(neg[n-1],1000)
print("PASS: R55 22 coarse sample intervals and all 17 R51 coefficient boxes")
