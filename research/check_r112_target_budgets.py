"""R112: paired DFT budgets, exact rational rounding; no kernel claim."""
from fractions import Fraction as Q
from math import factorial
from check_r108_g8_signed_boxes import A,mag,ceil,S,exp_bounds

sig,U,b=Q(1376,1000),Q(26,100),Q(38,100)
W=[];T=[]
for n in range(1,17):
    pair=mag(A(n))+mag(A(-n))
    e=exp_bounds(n*U/2,16)[1]**2
    W.append(ceil(S*pair*sig**n*e))
    T.append(ceil(S*pair*sig**n*2*(n*U)**11/factorial(11)))
assert W==[5415875864807,1546138614631,251619664129,64988675441,11365066122,2587591097,508647705,257847309,159252948,186435192,238785496,310653418,405596886,530364656,447904043,166258293]
assert T==[1,35,376,1772,2782,3628,2997,5089,8853,25465,71751,187436,455132,1036889,1442187,839498]
weighted=sum((i+1)*v for i,v in enumerate(W[:10]))
tail=sum(W[10:])+ceil(S*1280*b**17/(1-b))
taylor=sum(T[:10])
assert (weighted,tail,taylor)==(9604238606271,2247862202,50998)
assert Q(weighted,S)<Q(9605,1000)
assert Q(tail,S)<Q(2247863,10**9)
assert Q(taylor,S)<Q(51,10**9)
err=Q(tail,S)+Q(4014,10**9)*(3+2*Q(weighted,S))+Q(taylor,S)
assert err<Q(2338,10**6)
print('PASS R112: 32 paired ceilings; weighted, tail, Taylor',weighted,tail,taylor,'scale',S,'residual',err)
