import numpy as np, sys
from numpy.polynomial.legendre import leggauss
rng=np.random.default_rng(12345)
def comp(a,b,n,m=16):
    x,w=leggauss(m); e=np.linspace(a,b,n+1)
    xs=np.concatenate([(x+1)/2*(e[i+1]-e[i])+e[i] for i in range(n)])
    ws=np.concatenate([w/2*(e[i+1]-e[i]) for i in range(n)]); return xs,ws
def exactEP(n,k):
    """exact E sum_P d (RR+SR+RE+SE), finite n"""
    w=1.0/k
    tmax=min(1.0,60.0/((n-2)*w)); 
    t,wt=comp(0,tmax,40)
    s,ws=comp(0,1,40)
    g=((np.sqrt(t[:,None]**2+(w*s[None,:])**2))*(2*(1-s))[None,:]*ws[None,:]).sum(1)
    R=n*(n-1)*w*(wt*(1-t)*(1-w*t)**(n-2)*g).sum()
    tm2=min(1.0,60.0/((n-1)*w)); t2,wt2=comp(0,tm2,40)
    v,wv=comp(0,0.5,20)
    h=((np.sqrt(t2[:,None]**2+(w*v[None,:])**2))*2*wv[None,:]).sum(1)
    S=2*n*(wt2*(1-w*t2)**(n-1)*h).sum()
    SE=k*(1-w)**n
    return R,S,SE
def sim(n,k,reps):
    w=1.0/k; tot=[];tot_real=[]
    for _ in range(reps):
        x=rng.random(n);y=rng.random(n)
        s=np.minimum((y*k).astype(int),k-1)
        tau=np.where(s%2==0,x,1-x)
        # augmented: real + S_j (tau=0) + E_j (tau=1)
        js=np.arange(k); cy=(js+0.5)*w
        S_=np.concatenate([s,js,js]); T_=np.concatenate([tau,np.zeros(k),np.ones(k)])
        Y_=np.concatenate([y,cy,cy])
        order=np.lexsort((T_,S_))
        S_=S_[order];T_=T_[order];Y_=Y_[order]
        same=S_[1:]==S_[:-1]
        d=np.sqrt((T_[1:]-T_[:-1])**2+(Y_[1:]-Y_[:-1])**2)[same]
        assert same.sum()==n+k
        tot.append(d.sum())
        # real boustrophedon tour
        r=order<n
        Sr,Tr,Yr=S_[r],T_[r],Y_[r]
        X=np.where(Sr%2==0,Tr,1-Tr)
        L=np.sqrt(np.diff(X)**2+np.diff(Yr)**2).sum()+np.hypot(X[-1]-X[0],Yr[-1]-Yr[0])
        tot_real.append(L)
    return np.mean(tot),np.std(tot)/np.sqrt(reps),np.mean(tot_real)
if __name__=="__main__":
    c2=3.0078
    for n,reps in [(2000,400),(5000,200),(10000,100),(20000,60)]:
        k=int(round(np.sqrt(n)/np.sqrt(c2)))
        R,S,SE=exactEP(n,k)
        m,se,mr=sim(n,k,reps)
        print(f"n={n} k={k} exactE_P/sqrtn={(R+S+SE)/np.sqrt(n):.5f} (R={R/np.sqrt(n):.4f} S={S/np.sqrt(n):.4f}) simP/sqrt n={m/np.sqrt(n):.5f}+-{se/np.sqrt(n):.5f} (walk incl connectors {(m+1-1/k)/np.sqrt(n):.5f}) real tour/sqrtn={mr/np.sqrt(n):.5f}",flush=True)
