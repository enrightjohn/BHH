import numpy as np
from math import sqrt
import sys; sys.path.insert(0,'/tmp/b3')
from lp import solve_lp
c0=sqrt(3.0)
xs=np.unique(np.concatenate([np.linspace(0,4,200),np.linspace(4,40,60)]))
ys=np.linspace(0,c0,15)
def solve(mus,cc=c0,with_const=True,ymom=(1.0,None,None)):
    feats=[];cost=[];names=[]
    X,Y=np.meshgrid(xs,ys,indexing='ij'); X=X.ravel();Y=Y.ravel()
    # slope term s*x (free)
    feats.append(X); cost.append(1.0/cc); names.append("s*x")
    Ey=[1.0,cc/3,cc**2/6]
    for mu in mus:
        EE=cc/(cc+mu)   # E e^{-mu G/cc}
        for p in range(3):
            feats.append(Y**p*np.exp(-mu*X)); cost.append(Ey[p]*EE); names.append(f"mu={mu},y^{p}")
    A=np.stack(feats,1); b=np.sqrt(X**2+Y**2); cost=np.array(cost)
    free={0}
    x0=np.full(A.shape[1],1e-2); x0[0]=3.0
    # feasibility: need constant term large: use mu=0 constants if present
    for idx,nm in enumerate(names):
        if nm.startswith("mu=0") and nm.endswith("y^0"): x0[idx]=3.0
    r=A@x0-b
    if r.min()<=0:
        # add big to mu=0,y^0 or first y^0
        for idx,nm in enumerate(names):
            if nm.endswith("y^0"): x0[idx]+=-r.min()+1; break
    sol=solve_lp(cost,A,b,free,x0)
    return cost@sol,sol,names,A,b
if __name__=="__main__":
    for mus in ([0,1],[0,1,3],[0,1,2,4],[0,.5,1,2,4,8],[0,.5,1,2,3,5,8,12]):
        v,sol,names,A,b=solve(mus)
        print(mus,f"{v:.5f}  min(Q-r)={(A@sol-b).min():.2e}",flush=True)
