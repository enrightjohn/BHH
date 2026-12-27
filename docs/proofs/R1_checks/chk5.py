import math
from math import comb, sqrt
bad=0
# sum 1/sqrt i bound
for kap in range(2,400):
    for N in range(1,kap):
        s=sum(1/sqrt(i) for i in range(N,kap))
        if s>2*(sqrt(kap-1)-sqrt(N-1))+1e-12: bad+=1
        if 2*(sqrt(kap-1)-sqrt(N-1))>2*(kap-N)/sqrt(kap-1)+1e-12: bad+=1
        if 2*(kap-N)/sqrt(kap-1)>2*sqrt(2)*(kap-N)/sqrt(kap)+1e-12: bad+=1
print('1/sqrt sum chain violations',bad)
# E|N-kappa| for N~Bin(n,m^-2), (kappa-1)m^2<n<=kappa m^2
import itertools
worst=0;bad=0
for m in range(1,9):
    for kap in range(2,40):
        for n in range((kap-1)*m*m+1, kap*m*m+1, max(1,m*m//3)):
            p=1/m**2
            lw=[math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)+k*math.log(p)+(n-k)*math.log1p(-p) if p<1 else (0 if k==n else -1e9) for k in range(n+1)]
            w=[math.exp(x) for x in lw]
            e=sum(wk*abs(k-kap) for k,wk in enumerate(w))
            worst=max(worst,e/(sqrt(kap)+0.5))
            if e>sqrt(kap)+0.5+1e-9: bad+=1
print('E|N-kappa| <= sqrt(kappa)+1/2 : violations',bad,' max ratio',round(worst,3))
