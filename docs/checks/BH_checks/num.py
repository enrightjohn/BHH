import numpy as np, math
rng=np.random.default_rng(1)
nodeX=np.array([0,.25,.5,1,2.])
qTab=np.array([[1e-3,1,0],[.251,.543,.241],[.501,.289,.333],[1.001,.091,.325],[2.001,.017,.220]])
def ramp(a,x): return np.maximum(x-a,0)
slope=np.array([[(qTab[i+1,j]-qTab[i,j])/(nodeX[i+1]-nodeX[i]) for i in range(4)] for j in range(3)])
def interpA(j,x):
    r=qTab[0,j]+0*x
    for i in range(4): r=r+slope[j,i]*(ramp(nodeX[i],x)-ramp(nodeX[i+1],x))
    return r
def Afun(j,x): return interpA(j,x)+(ramp(2,x) if j==0 else 0)
# node values / continuity / nonneg
for i in range(5):
    for j in range(3): assert abs(interpA(j,np.array(nodeX[i]))-qTab[i,j])<1e-12
xs=np.concatenate([np.linspace(0,80,20001),rng.uniform(0,3,20000),nodeX,nodeX+1e-9,nodeX-1e-9]); xs=xs[xs>=0]
for j in range(3): assert (interpA(j,xs)>=0).all()
ys=np.concatenate([np.linspace(0,1.75,3501),rng.uniform(0,1.75,3000),[0,1.75,0.8652,0.8678,0.3]])
mn=1e9;arg=None
X,Y=np.meshgrid(xs,ys,indexing='ij')
lhs=np.sqrt(X**2+Y**2); rhs=Afun(0,X)+Afun(1,X)*Y+Afun(2,X)*Y**2
sl=rhs-lhs; print("dist_le_hat min slack",sl.min(), "at",X.flat[sl.argmin()],Y.flat[sl.argmin()])
# fine local around small x
X,Y=np.meshgrid(np.linspace(0,2.2,2201),np.linspace(0,1.75,1751),indexing='ij')
sl=Afun(0,X)+Afun(1,X)*Y+Afun(2,X)*Y**2-np.sqrt(X**2+Y**2); print("fine min slack",sl.min(),X.flat[sl.argmin()],Y.flat[sl.argmin()])
# dEdge<=fH
def aA(n,j,t):
    s=math.sqrt(n); return s**j/s*Afun(j,s*t)
def fH(n,t,u): return aA(n,0,t)+aA(n,1,t)*np.abs(u)+aA(n,2,t)*u**2
worst=1e9
for n in list(range(1,60))+[100,333,1000,10**4,10**5,10**6,10**8]:
    s=math.sqrt(n)
    kmin=max(1,math.ceil(s/1.75-1e-12))
    for k in set([kmin,kmin+1,kmin+3,3*kmin+7]):
        if s>1.75*k+1e-12: continue
        t=np.concatenate([rng.uniform(0,1,20000),rng.uniform(0,3/s,20000),nodeX/s,[0,1]]); t=t[(t>=0)]
        u=np.concatenate([rng.uniform(-1/k,1/k,20000),[1/k]*20000,[-1/k]*20000,[0]*20000]); u=u[:len(t)] if len(u)>len(t) else u
        m=min(len(t),len(u)); t=t[:m]; u=u[:m]
        d=np.sqrt(t**2+u**2); f=fH(n,t,u)
        w=(f-d).min(); worst=min(worst,w)
        if w<-1e-12: print("VIOLATION",n,k,w)
print("dEdge<=fH worst slack",worst)
