"""Exact rational replay of the central-tail and trace-14 geometry budgets.
Not a substitute for Lean acceptance or actual Fourier applications.
"""
from fractions import Fraction as F
from math import factorial


def exp_lower(x):
    assert x >= 0
    return sum((x**j / factorial(j) for j in range(10)), F(0))


def atan_bounds(x, n=20):
    s = sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n)), F(0))
    t = (-1)**n*x**(2*n+1)/F(2*n+1)
    return min(s, s+t), max(s, s+t)


# Machin identity: pi=16 atan(1/5)-4 atan(1/239).
l1,u1=atan_bounds(F(1,5)); l2,u2=atan_bounds(F(1,239))
assert F(31415,10000) < 16*l1-4*u2
assert 16*u1-4*l2 < F(22,7)

for tag, Y, C, M, q, pilow in [
    ('21',F(2,5),700,1500,F(82,1000),F(314,100)),
    ('32',F(1,4),300,640,F(208,1000),F(3141,1000)),
    ('14',F(1,5),300,660,F(285,1000),F(314,100)),
]:
    assert q*exp_lower(2*pilow*Y)>1
    assert 2*C <= M*(1-q*q)
    print(f'PASS central tail {tag}')

# Trace-14 continuous line, common to profiles (4,1), (4,3).
rl,rh=F(69282,10000),F(69283,10000)
assert rl**2<48<rh**2
assert 7+rh<14 and exp_lower(F(53,20))>7+rh
x=F(53,50)
assert x<F(314,200)
assert 1-x*x/2+x**4/24-x**6/720>F(48,100)
assert x-x**3/6+x**5/120-x**7/5040+x**9/362880<F(88,100)
assert 2*F(48,100)/(14+1+2*F(88,100))>F(1,50)
assert 4/(2-2*F(88,100))<20
assert F(22,7)*80+5<300
assert exp_lower(F(5))>128
print('PASS trace-14 geometry (41 and 43)')

# Exact word matrices and projective signs, not the global word theorem.
def mul(X,Y):
    a,b,c,d=X; e,f,g,h=Y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
for w,target in [('AAB',(7,-4,2,-1)),('AAAB',(11,-6,2,-1)),('AABAB',(13,-10,4,-3)),('AAAAB',(15,-8,2,-1)),('AABABAB',(19,-16,6,-5))]:
    X=(1,0,0,1)
    for letter in w:
        X=mul(X,(1,2,0,1) if letter=='A' else (1,0,-2,1))
    if X[0]+X[3]<0:
        X=tuple(-v for v in X)
    assert X==target
    a,b,c,d=X
    assert a*d-b*c==1 and (a%2,b%2,c%2,d%2)==(1,0,0,1)
print('PASS all five signed representative matrices')
