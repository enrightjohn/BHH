import numpy as np
from math import factorial
def tri_moment(j): return 2.0/((j+1)*(j+2))
def solve_lp(cost,A,b,free,x0,iters=200):
    """min cost.x s.t. A x >= b, x_i >= 0 for i not in free. barrier method, x0 strictly feasible."""
    n=len(cost); x=x0.copy()
    nonneg=np.array([i not in free for i in range(n)])
    def slack(x): return np.concatenate([A@x-b, x[nonneg]])
    Bm=np.vstack([A,np.eye(n)[nonneg]])
    bb=np.concatenate([b,np.zeros(nonneg.sum())])
    assert (Bm@x-bb>0).all()
    t=1.0
    for outer in range(60):
        for it in range(60):
            s=Bm@x-bb
            g=t*cost-(Bm/s[:,None]).sum(0)
            H=(Bm/s[:,None]**1).T@(Bm/s[:,None])
            H+=1e-14*np.eye(n)*np.trace(H)/n
            dx=-np.linalg.solve(H,g)
            dec=-g@dx
            if dec<1e-11: break
            a=1.0
            while True:
                xn=x+a*dx
                if (Bm@xn-bb>0).all():
                    sn=Bm@xn-bb
                    fo=t*cost@x-np.log(s).sum(); fn=t*cost@xn-np.log(sn).sum()
                    if fn<=fo-0.25*a*dec: break
                a*=0.5
                if a<1e-14: break
            if a<1e-14: break
            x=xn
        if len(Bm)/t<1e-9: break
        t*=4
    return x
def poly_bound(c,dG,dT,gmax=60,free=((1,0),(0,0)),Gs=8.0,ngrid=(120,17)):
    mons=[(i,j) for i in range(dG+1) for j in range(dT+1)]
    gg=np.unique(np.concatenate([np.linspace(0,12,ngrid[0]),np.linspace(12,gmax,40)]))
    tt=np.linspace(0,1,ngrid[1])
    Gm,Tm=np.meshgrid(gg,tt,indexing='ij'); Gm=Gm.ravel();Tm=Tm.ravel()
    A=np.stack([(Gm/Gs)**i*Tm**j for (i,j) in mons],1)
    b=np.sqrt(Gm**2/c**2+c**2*Tm**2)
    cost=np.array([factorial(i)/Gs**i*tri_moment(j) for (i,j) in mons])
    fr={mons.index(m) for m in free if m in mons}
    x0=np.zeros(len(mons))
    # strictly feasible start
    for idx,(i,j) in enumerate(mons):
        pass
    x0[:]=1e-3
    x0[mons.index((dG,0))]=5.0*Gs**dG/ (Gs**dG) if dG>=2 else 5.0
    x0[mons.index((0,0))]=20.0
    # ensure feasibility by scaling constant term
    r=A@x0-b
    if r.min()<=0: x0[mons.index((0,0))]+= -r.min()+1.0
    x=solve_lp(cost,A,b,fr,x0)
    val=cost@x
    coef={m:x[idx]/Gs**m[0] for idx,m in enumerate(mons)}
    return val,coef
