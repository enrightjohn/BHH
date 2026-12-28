import numpy as np, itertools, math
rng=np.random.default_rng(1)
def dm(P): 
    D=np.sqrt(((P[:,None,:]-P[None,:,:])**2).sum(-1)); return D
def d1d2(D):
    n=len(D); A=D.copy(); np.fill_diagonal(A,np.inf); S=np.sort(A,axis=1); return S[:,0],S[:,1]
def tsp(D):
    n=len(D)
    if n<=1: return 0.0
    best=1e18
    for perm in itertools.permutations(range(1,n)):
        p=(0,)+perm; L=sum(D[p[i],p[(i+1)%n]] for i in range(n)); best=min(best,L)
    return best
def mst(D):
    n=len(D)
    if n<=1: return 0.0
    inT=[0]; w=0; d=D[0].copy(); used=np.zeros(n,bool); used[0]=True
    for _ in range(n-1):
        dd=np.where(used,np.inf,d); j=int(dd.argmin()); w+=dd[j]; used[j]=True; d=np.minimum(d,D[j])
    return w
bad=0
for trial in range(3000):
    n=rng.integers(3,9)
    P=rng.random((n,2))
    if trial%3==0: # duplicates / ties
        P=np.round(P*3)/3
    D=dm(P); d1,d2=d1d2(D); L=tsp(D); M=mst(D)
    if d1.sum()+d2.sum()>2*L+1e-9: bad+=1; print("A fail",n)
    if d1.sum()>L+1e-9: bad+=1; print("L>=N fail")
    if d1.sum()-d1.max()>M+1e-9 : bad+=1; print("rooted fail")
    if d1.sum()-d1.min()>M+1e-9 : bad+=1; print("rooted fail min")
    if L>2*M+1e-9 or M>L+1e-9: bad+=1
print("bad",bad)
# n=2 edge: A false? (n=2 nn2 junk)
P=rng.random((2,2)); D=dm(P); print("n=2: N=",2*D[0,1]," L=",2*D[0,1])
# tail formula for d2 in Poisson-like: E d2 sqrt n for n=2000 interior points only
n=4000; reps=20; vals=[];vals1=[]
for _ in range(reps):
    P=rng.random((n,2)); 
    from math import sqrt
    # use grid trick for speed: sort & brute for subset of interior points
    idx=np.where((P[:,0]>.2)&(P[:,0]<.8)&(P[:,1]>.2)&(P[:,1]<.8))[0][:300]
    for i in idx:
        dd=np.sqrt(((P-P[i])**2).sum(1)); dd[i]=np.inf; s=np.partition(dd,1)[:2]; vals.append(s[1]); vals1.append(s[0])
print("interior E d1 sqrt n",np.mean(vals1)*math.sqrt(n),"E d2 sqrt n",np.mean(vals)*math.sqrt(n))
# integral
from math import pi,exp
s=np.linspace(0,12,2400001); f=np.exp(-pi*s**2)*(1+pi*s**2); print("integral",np.trapezoid(f,s))
# domination check: tailG2 n s <= pi(1+s^2) exp(-s^2/24), quadrature over z
def A_disc(z,r,N=400):
    # area of disc radius r about z in unit square by grid
    g=(np.arange(N)+.5)/N; X,Y=np.meshgrid(g,g,indexing='ij')
    return ((X-z[0])**2+(Y-z[1])**2<=r*r).mean()
import sys
worst=0
zs=[(a,b) for a in (0.05,0.25,0.5) for b in (0.05,0.25,0.5)]
w={ (0.05,0.05):4,(0.25,0.05):8,(0.5,0.05):4,(0.05,0.25):8,(0.25,0.25):16,(0.5,0.25):8,(0.05,0.5):4,(0.25,0.5):8,(0.5,0.5):4}
tot=sum(w.values())
for n in (3,4,5,8,20,100):
    for sv in (0.3,1,2,3,4,6,8):
        r=sv/math.sqrt(n); k=n-1; val=0
        for z in zs:
            A=A_disc(z,r,200); val+=w[z]*((1-A)**k+k*A*(1-A)**(k-1))
        val/=tot
        bound=pi*(1+sv*sv)*math.exp(-sv*sv/24)
        worst=max(worst,val/bound)
        if val>bound: print("VIOL",n,sv,val,bound)
print("worst ratio",worst)
