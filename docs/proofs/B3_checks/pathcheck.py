import numpy as np
from math import sqrt,ceil
rng=np.random.default_rng(7)
xn=np.array([0,.25,.5,1,2.0])
Q=np.array([(0.001,1.000,0.000),(0.251,0.543,0.241),(0.501,0.289,0.333),(1.001,0.091,0.325),(2.001,0.017,0.220)])
def majorant(x,y):
    # x>=0 ; interpolate coefficients linearly between nodes (hat weights), tail beyond last node
    xc=np.minimum(x,xn[-1])
    idx=np.clip(np.searchsorted(xn,xc,side='right')-1,0,len(xn)-2)
    a=xn[idx];b=xn[idx+1];u=(xc-a)/(b-a)
    q=(1-u)[:,None]*Q[idx]+u[:,None]*Q[idx+1]
    return q[:,0]+q[:,1]*y+q[:,2]*y**2+(x-xc)
def run(n,reps):
    k=int(ceil(sqrt(n/3.0)));w=1.0/k; js=np.arange(k); cy=(js+.5)*w
    res=[];ok=True;minslack=1e9
    for _ in range(reps):
        x=rng.random(n);y=rng.random(n)
        s=np.minimum((y*k).astype(int),k-1); tau=np.where(s%2==0,x,1-x)
        S_=np.concatenate([s,js,js]);T_=np.concatenate([tau,np.zeros(k),np.ones(k)]);Y_=np.concatenate([y,cy,cy])
        o=np.lexsort((T_,S_));S_=S_[o];T_=T_[o];Y_=Y_[o]
        same=S_[1:]==S_[:-1]
        dt=(T_[1:]-T_[:-1])[same];dy=np.abs(Y_[1:]-Y_[:-1])[same]
        d=np.sqrt(dt**2+dy**2)
        F=majorant(sqrt(n)*dt,sqrt(n)*dy)/sqrt(n)
        minslack=min(minslack,(F-d).min()); res.append(F.sum())
    return np.mean(res)/sqrt(n),minslack
for n,reps in [(2000,200),(20000,40)]:
    m,ms=run(n,reps); print(f"n={n}: mean majorant sum/sqrt n={m:.5f}, min pointwise slack={ms:.2e}")
