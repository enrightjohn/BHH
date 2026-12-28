import numpy as np, math
from math import comb
rng=np.random.default_rng(7)
def prim(P):
    n=len(P)
    if n<2: return 0.0
    inT=np.zeros(n,bool); inT[0]=True
    d=np.hypot(P[:,0]-P[0,0],P[:,1]-P[0,1]); W=0.0
    for _ in range(n-1):
        dd=np.where(inT,np.inf,d); k=int(np.argmin(dd)); W+=dd[k]; inT[k]=True
        d=np.minimum(d,np.hypot(P[:,0]-P[k,0],P[:,1]-P[k,1]))
    return W
R=600
a={0:0.0,1:0.0}
for k in range(2,81): a[k]=np.mean([prim(rng.random((k,2))) for _ in range(R)])
for (n,m) in [(200,3),(320,4),(100,2),(81,3)]:
    p=1/m**2
    w=[comb(n,k)*p**k*(1-p)**(n-k) for k in range(n+1)]
    Ea=sum(w[k]*a.get(k,a[80]*math.sqrt(k/80)) for k in range(n+1))  # k>80 negligible mass
    an=np.mean([prim(rng.random((n,2))) for _ in range(300)])
    print(n,m,'a(n)=%.3f  m*E a(N)=%.3f  m*E a(N)+(1+sqrt2)m=%.3f'%(an,m*Ea,m*Ea+(1+math.sqrt(2))*m))
# Lipschitz  |a(N)-a(kappa)|*sqrt(kappa)/|N-kappa|
mx=0
for kap in range(2,81):
    for N in range(0,81):
        if N!=kap: mx=max(mx,abs(a[N]-a[kap])*math.sqrt(kap)/abs(N-kap))
print('max |a(N)-a(kappa)| sqrt(kappa)/|N-kappa| over N,kappa<=80:',round(mx,3))
