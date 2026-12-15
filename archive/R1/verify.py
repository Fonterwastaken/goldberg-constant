"""Exact rational checks for R1; no floating-point comparison is used."""
from fractions import Fraction as F
from math import factorial

def exp_upper(x):
    assert 0 < x < 22
    return sum((x**k / factorial(k) for k in range(21)), F(0)) + x**21 / factorial(21) / (1 - x / 22)

for x, upper in [(F(13,5), F(27,2)), (F(381,100), F(500,11)), (F(14,5), F(17)), (F(25,7), F(500,13))]:
    assert exp_upper(x) < upper, (x, upper)
assert F(22,7)**2 < F(99,10)
assert F(99,10)/F(13,5) < F(381,100)
assert F(13,500)**2 < 1-F(99,100)**2
assert F(199,100)**2 > F(6,5)**7
assert F(6,5)*F(11,500) > F(13,500)

def partitions(n, cap=None):
    if n == 0:
        yield ()
    else:
        for k in range(1, min(n, cap if cap is not None else n)+1):
            for rest in partitions(n-k, k):
                yield (k,) + rest

cases=[]
for m,n in [(2,1),(3,1),(3,2)]:
    for p in partitions(m):
        for s in partitions(n):
            if len(p)+len(s)>=3:
                cases.append((m,n,p,s))
assert len(cases)==8
for case in cases:
    print(case)
print('PASS: rational inequalities and eight partition patterns')
