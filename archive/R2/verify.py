from itertools import product
import sympy as s
from math import exp, pi, acosh

def det(v,w): return v[0]*w[1]-v[1]*w[0]
def P(v):
    a,b=v
    return s.Matrix([[1-2*a*b,2*a*a],[-2*b*b,1+2*a*b]])
def S(x,y,z): return x*x+y*y+z*z-2*x*y*z

a,b,c,d,e,f=s.symbols('a b c d e f')
u,v,w=(a,b),(c,d),(e,f)
x,y,z=det(u,v),det(v,w),det(w,u)
assert s.expand(s.trace(P(u)*P(v)*P(w))-(2-4*S(x,y,z)))==0
assert s.expand(P(v).det()-1)==0
# Exact symbolic Hurwitz move: (u,v,w) -> (v, P(v)^(-1)u, w).
u1=(a+2*x*c,b+2*x*d)
assert all(s.expand(t)==0 for t in P(u)*P(v)-P(v)*P(u1))
assert s.expand(det(v,u1)+x)==0
assert s.expand(det(u1,w)-(2*x*y-z))==0
assert s.expand(det(w,v)+y)==0
x,y,z=s.symbols('x y z')
assert s.expand(S(x,y,2*x*y-z)-S(x,y,z))==0
# Residues modulo eight suffice to check the full congruence.
for x,y,z in product(range(1,8,2),range(1,8,2),range(0,8,2)):
    assert S(x,y,z)%8==2
    assert (2-4*S(x,y,z)+6)%32==0
print('PASS: symbolic trace, determinant, Hurwitz and Vieta identities; all 64 parity-residue cases')
# Finite sanity check of the unbounded descent argument in PROOF.md.
count=0
for x in range(1,121):
    for y in range(x,121):
        for z in range(y,121):
            if S(x,y,z)!=2: continue
            count+=1
            while x*y*z:
                q=2*x*y-z
                assert 0<=q<z
                assert S(x,y,q)==2
                x,y,z=sorted((x,y,q))
            assert (x,y,z)==(0,1,1)
print(f'PASS: {count} positive sorted solutions in [1,120]^3 descend to (0,1,1); finite check only')
print('Numerical threshold (illustrative, not interval certified):',exp(-pi*pi/acosh(13)))
