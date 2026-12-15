"""R10: exact arithmetic only; see proof for analytic hypotheses."""
from fractions import Fraction as Q
from math import factorial

def cosh_hi(x, n=12):
    s=sum((x**(2*j)/factorial(2*j) for j in range(n+1)),Q(0))
    return s+x**(2*n+2)/factorial(2*n+2)/(1-x*x/Q((2*n+3)*(2*n+4)))
def sinh_hi(x,n=12):
    s=sum((x**(2*j+1)/factorial(2*j+1) for j in range(n+1)),Q(0))
    return s+x**(2*n+3)/factorial(2*n+3)/(1-x*x/Q((2*n+4)*(2*n+5)))
p,b=Q(326817,100000),Q(163736,100000)
assert sinh_hi(Q(19,10))<p
assert b*b>p*p-8
T=Q(47,10)
n=2048; scale=10**14; total=0
for i in range(1,n+1):
    t=T*i/(2*n)
    S=p*cosh_hi(t)+b*sinh_hi(t)
    val=T/n*S*S/(1+S*S)*scale
    total+=-(-val.numerator//val.denominator)
I=Q(total,scale)
L=Q(4584863339,10**9)
assert cosh_hi(L/2)<5
assert I<L
print('PASS: G8 one-point paired-orbit integral <', float(I), '<',float(L))
def exp_hi(x,n=20):
    t=x/16
    return (sum((t**j/factorial(j) for j in range(n+1)),Q(0))+t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16
def tanh_hi(x):
    e=exp_hi(2*x)
    return (e-1)/(e+1)
assert Q(47,10)*tanh_hi(Q(5,2))**2<L
L1=Q(3525494348,10**9)
assert cosh_hi(L1/2)<3
assert Q(17,4)*tanh_hi(Q(15,8))**4<L1
print('PASS: G8 uniform paired-orbit D<=5; G1 uniform four-orbit D<=15/4')
print('PASS: all comparisons are exact; the uniform orbit bounds themselves are OPEN')
