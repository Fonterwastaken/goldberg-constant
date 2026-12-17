"""R106 exact rational reconstruction of original source box integers."""
from pathlib import Path
from fractions import Fraction as Q
import ast
root=Path(__file__).resolve().parents[1]
def table(path,name):
    s=(root/path).read_text().split('def '+name+' : List (List ℕ) :=',1)[1]
    return ast.literal_eval(s.split(']]',1)[0].strip()+']]')
lo,hi=Q(314159265358979323846,10**20),Q(314159265358979323847,10**20)
R=Q(159688,10**6)
def ceil(x):return -((-x.numerator)//x.denominator)
for E,N,S,expected in [(Q(15359,10**5),3,10**9,table('Goldberg/R24ShortCertificate.lean','boxU')),(Q(5063,10**5),6,10**12,table('research/upstream/R106SourceBoxes.lean','r106_G8_boxU'))]:
    for i in range(4):
        l=E*(i-2)/2;h=E*(i-1)/2
        for j in range(-N,N+1):
            if j==0:
                assert expected[i][N]==0
                continue
            n=abs(j);a,b=(E+h,E-l) if j>0 else (E-l,E+h)
            x=4*(R**n*a+R**(3*n)*b)/(1-R**(4*n))*S
            assert ceil(lo*x)==ceil(hi*x)==expected[i][j+N]
    print('PASS R106 source box integers:',4*2*N,'scale',S)
