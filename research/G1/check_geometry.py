"""Exact scalar and word checks for the G1 variational argument."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
r=Q(51,2000)
d=Q(1,100000)
assert r**4/(1-2*r*r)<Q(1,10**6)
assert 2*Q(1,10**6)<d
assert 1-8*d/(1-d)>Q(99,100)
assert 4/(1+d)-2/(1-d)>Q(99,100)
assert 1/(1+d)**2>Q(99,100)
assert Q(3,5)<Q(99,100)
# Exact rational exponential upper comparison, x>=0, x<=16.
def exp_hi(x):
    n=24;t=x/16
    return (sum((t**j/factorial(j) for j in range(n+1)),Q(0))+
        t**(n+1)/factorial(n+1)/(1-t/Q(n+2)))**16
assert exp_hi(Q(366,100))<1/r
assert Q(99,100)**2<1-r**6
assert exp_hi(Q(68,100))<Q(199,100)
assert Q(366,100)+Q(2,3)*Q(68,100)>Q(376,100)
x=Q(263,100);P=Q(31416,10000)
c=sum((x**(2*j)/factorial(2*j) for j in range(21)),Q(0))
assert c+x**42/factorial(42)/(1-x*x/Q(43*44))<7
assert P*P/x<Q(376,100)
M={'A':(1,2,0,1),'a':(1,-2,0,1),'B':(1,0,-2,1),'b':(1,0,2,1)}
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
traces={}
for n in (3,5):
    found=set()
    for w in product(M,repeat=n):
        if any(w[i].swapcase()==w[(i+1)%n] for i in range(n)):continue
        if w.count('A')-w.count('a')!=2 or w.count('B')-w.count('b')!=1:continue
        m=(1,0,0,1)
        for letter in w:m=mul(m,M[letter])
        found.add(m[0]+m[3])
    traces[n]=found
assert traces=={3:{-6},5:{-38}}
print('PASS: G1 monodromy trace/word gate, exact collision-independent estimates')
