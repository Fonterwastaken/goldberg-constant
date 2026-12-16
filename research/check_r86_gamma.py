"""Independent exact regression of balanced Euclidean projective generation.
Finite tests do not prove the unbounded theorem or identify analytic winding.
"""

def mul(X,Y):
    a,b,c,d=X; e,f,g,h=Y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def upper(k): return (1,2*k,0,1)
def lower(k): return (1,0,2*k,1)
def neg(X): return tuple(-v for v in X)
def balanced(x,y):
    assert y != 0
    d=abs(y)
    m=(x+d)//(2*d)
    k=-m if y>0 else m
    assert abs(x+2*k*y)<=abs(y)
    return k

def generate(X):
    Y=X; steps=[]
    while Y[2]:
        a,b,c,d=Y
        assert a%2==1 and c%2==0 and a*d-b*c==1
        size=abs(a)+abs(c)
        if abs(a)>abs(c):
            k=balanced(a,c); steps.append(upper(-k)); Y=mul(upper(k),Y)
        else:
            k=balanced(c,a); steps.append(lower(-k)); Y=mul(lower(k),Y)
        assert abs(Y[0])+abs(Y[2])<size
    a,b,c,d=Y
    assert a==d and abs(a)==1 and b%2==0
    W=upper(a*b//2)
    for X0 in reversed(steps): W=mul(X0,W)
    assert X==(W if a==1 else neg(W))
    return len(steps)

N=100
count=max_steps=0
for a in range(-N+1,N,2):
    for b in range(-N,N+1,2):
        for c in range(-N,N+1,2):
            if (1+b*c)%a: continue
            d=(1+b*c)//a
            if abs(d)>N or d%2!=1: continue
            max_steps=max(max_steps,generate((a,b,c,d)))
            count+=1
assert count>1000
print(f'PASS: {count} determinant-one Gamma(2) matrices, max {max_steps} strict reductions, entry bound {N}')
