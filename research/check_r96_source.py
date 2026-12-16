"""Exact scalar checks for R96, not Lean proof acceptance."""
from fractions import Fraction as Q
from math import factorial
R=Q(159688,1000000); pi_upper=Q(3141593,1000000)
assert R*R>Q(51,2000)
def exp_upper4(x):
    assert 0<=x<=4
    y=x/4
    return (sum(y**j/factorial(j) for j in range(12))+y**12*13/(factorial(12)*12))**4
assert Q(28284271,10000000)**2<8
assert Q(48989794,10000000)**2<24
lr=Q(3669076,1000000)
assert exp_upper4(lr)<Q(2000,51)
for name,l,sqrtlo,k,E,N,cap,tail in [
    ('G1',Q(1762747,1000000),Q(28284271,10000000),3,Q(15359,100000),3,Q(76,100),Q(3,1000)),
    ('G8',Q(2292431,1000000),Q(48989794,10000000),5,Q(5063,100000),6,Q(26,100),Q(1,100000)),
]:
    assert exp_upper4(l)<k+sqrtlo
    assert pi_upper/(4*l)-lr/(4*pi_upper)<E
    C=8*Q(22,7)*E/(1-R**4)
    mass=C*(R/(1-R)+R**3/(1-R**3))
    rem=C*(R**(N+1)/(1-R)+R**(3*(N+1))/(1-R**3))
    assert mass<cap and rem<tail
    print(f'PASS {name}: mass < {cap}, tail after {N} positive/negative pairs < {tail}; scalar width verified')
