from fractions import Fraction as F
import math
tab={0:(F(1,1000),F(1),F(0)),1:(F(251,1000),F(543,1000),F(241,1000)),2:(F(501,1000),F(289,1000),F(333,1000)),3:(F(1001,1000),F(91,1000),F(325,1000)),4:(F(2001,1000),F(17,1000),F(220,1000))}
xs=[F(0),F(1,4),F(1,2),F(1),F(2)]
cden=[1,3,6]
# Jc j lam = q0/lam + sum slope*(e^{-lam x_i}-e^{-lam x_{i+1}})/lam^2 + [j=0] e^{-2lam}/lam^2 ; lam=7/4; e^{-lam x}= t^m, t=e^{-7/16}, x=m/4 -> m=0,1,2,4,8
lam=F(7,4)
# polynomial in t: coefficient dict
from collections import defaultdict
poly=defaultdict(F)
mexp=[0,1,2,4,8]
for j in range(3):
    pref=F(7,4)*(F(7,4)**j/cden[j])
    poly[0]+=pref*tab[0][j]/lam
    for i in range(4):
        sl=(tab[i+1][j]-tab[i][j])/(xs[i+1]-xs[i])
        poly[mexp[i]]+=pref*sl/lam**2
        poly[mexp[i+1]]-=pref*sl/lam**2
    if j==0: poly[8]+=pref/lam**2
print(dict(poly))
claimed={0:F(1753,3000)+F(10217,42000),1:F(581,6000),2:F(71,750),4:F(651,8000),8:F(1327,24000)}
print({k:(poly.get(k,0)==v) for k,v in claimed.items()}, set(poly)-set(claimed))
for k in poly: print(k,poly[k],claimed.get(k),poly[k]-claimed.get(k,0))
t=math.exp(-7/16); print("t",t, "Kc",sum(float(c)*t**m for m,c in poly.items()))
# rational bound on t
# exp(7/16) > 1/0.6457 ?  Taylor lower bound
x=F(7,16); s=sum(x**k/math.factorial(k) for k in range(6)); print(float(s), float(1/F(6457,10000)))
for n in range(1,7):
    s=sum(x**k/math.factorial(k) for k in range(n+1)); print(n,float(s), s>F(10000,6457))
P=lambda t: sum(c*t**m for m,c in claimed.items())
tt=F(6457,10000); print(float(P(tt)), P(tt)<F(9455,10000), P(tt)<F(946,1000))
