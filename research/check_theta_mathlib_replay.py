"""Replay the theta certificate with elementary functions chosen to match
Mathlib's exp_bound', sum_le_exp_of_nonneg and abs_log_sub_add_sum_range_le.
The interval computation is still Python, not a Lean proof of the table.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
import sys
import runpy

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'round'))
import cert_extra as base
I,C,S,PI=base.I,base.C,base.S,base.PI

def log_local(x):
    x=I(x)
    t=1-x
    q=Q(t.absmax(),S)
    assert q<=Q(1,2)
    a=I(0);v=t
    for j in range(1,101):
        a-=v/j
        v*=t
    return a.inflate(q**101/(1-q))

LOG2=-log_local(Q(1,2))
def log(x):
    x=I(x)
    assert x.l>0
    k=0
    # midpoint in [0.7,1.4]; both endpoints checked by log_local
    while 5*(x.l+x.h)>14*S:
        x=x/2;k+=1
    while 5*(x.l+x.h)<7*S:
        x=x*2;k-=1
    return log_local(x)+k*LOG2

def exp_nonneg(x):
    x=I(x)
    assert 0<=x.l<=x.h<=16*S
    t=x/16;term=I(1);a=term
    # Mathlib Real.exp_bound' with n=41; the lower bound is
    # sum_le_exp_of_nonneg. No independently justified geometric tail.
    for j in range(1,41):
        term=term*t/j;a+=term
    tail=t**41*42/(factorial(41)*41)
    return I.raw(a.l,a.h+tail.h)**16

def exp(x):
    x=I(x)
    if x.l>=0:return exp_nonneg(x)
    if x.h<=0:return exp_nonneg(-x).inv()
    return I.raw(exp_nonneg(I.raw(-x.l,-x.l)).inv().l,
                 exp_nonneg(I.raw(x.h,x.h)).h)

def unit_exp(y):
    y=I(y)
    k=(y.l+y.h+2*PI.l)//(4*PI.l)
    y=y-2*k*PI
    assert y.absmax()<=4*S
    # Direct complex Taylor with n=80, norm <=4.  Mathlib
    # Complex.exp_bound' gives remainder 2*4^80/80!.
    z=C(0,y);term=C(1);a=term
    for j in range(1,80):
        term=term*z
        term=C(term.r/j,term.i/j)
        a+=term
    e=Q(2*4**80,factorial(80))
    return C(a.r.inflate(e),a.i.inflate(e))

def cexp(z):
    z=C(z)
    u=unit_exp(z.i)
    e=exp(z.r)
    return C(e*u.r,e*u.i)

# Keep the original rigorous PI and sqrt intervals. Only swap the
# elementary implementations at the exact same 128-point grids.
base.log=log
base.exp=exp
base.sin=lambda x:unit_exp(x).i
base.cos=lambda x:unit_exp(x).r
base.cexp=cexp
if __name__=='__main__':
    runpy.run_path(str(HERE/'check_theta_coefficients.py'),run_name='__main__')
    print('PASS Mathlib-style elementary replay of all five theta certificates',flush=True)
