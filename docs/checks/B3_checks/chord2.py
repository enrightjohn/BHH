import numpy as np
from math import exp
def wG(nodes):
    """E hat_i(G) for general nodes (nodes[0]=0), last node: hat=1 beyond, plus tail handled outside"""
    n=len(nodes); E=np.zeros(n)
    for i in range(n-1):
        a,b=nodes[i],nodes[i+1]; h=b-a
        # int_a^b (b-g)/h e^-g dg ; int_a^b (g-a)/h e^-g dg
        Ia=(exp(-a)*(b-a) - (exp(-a)-exp(-b)) )/h   # int (b-g) e^-g = e^-a (b-a) - (e^-a - e^-b)... check below
        # exact: int_a^b (b-g)e^{-g}dg = (b-a)e^{-a} - (e^{-a}-e^{-b})  (integration by parts) 
        Ib=(exp(-a)-exp(-b))/1.0*1 - Ia*h   # int (g-a) e^-g = (a - a)..., use identity int (b-a) e^-g = h(e^-a-e^-b)
        Ib=(h*(exp(-a)-exp(-b))-Ia*h)/h
        E[i]+=Ia; E[i+1]+=Ib
    E[-1]+=exp(-nodes[-1])
    return E
def wT(nodes):
    from numpy.polynomial.legendre import leggauss
    x,w=leggauss(8); n=len(nodes); E=np.zeros(n)
    for i in range(n-1):
        a,b=nodes[i],nodes[i+1]; t=(x+1)/2*(b-a)+a; ww=w*(b-a)/2; d=2*(1-t)
        E[i]+=(ww*d*(b-t)/(b-a)).sum(); E[i+1]+=(ww*d*(t-a)/(b-a)).sum()
    return E
def val(c,gn,tn):
    g=np.array(gn);t=np.array(tn)
    psi=np.sqrt(g[:,None]**2/c**2+c**2*t[None,:]**2)
    return (psi*wG(gn)[:,None]*wT(tn)[None,:]).sum()+exp(-gn[-1])/c
def best(gn,tn):
    cs=np.linspace(1.6,1.9,31); v=[val(c,gn,tn) for c in cs]; i=int(np.argmin(v)); return v[i],cs[i]**2
def optimise(mG,mT,Gmax=10,iters=400,seed=0):
    rng=np.random.default_rng(seed)
    gn=list(np.linspace(0,Gmax,mG)); tn=list(np.linspace(0,1,mT)); c=1.75
    cur=val(c,gn,tn); step=0.3
    for it in range(iters):
        improved=False
        for arr,lo,hi in [(gn,None,None),(tn,None,1.0)]:
            for i in range(1,len(arr) - (1 if arr is tn else 0)):
                for d in (+step,-step):
                    old=arr[i]; arr[i]=old+d*(1 if arr is gn else 0.2)
                    ok=arr[i-1]<arr[i]<(arr[i+1] if i+1<len(arr) else 1e9)
                    if arr is tn: ok=ok and arr[i]<1.0 and arr[i]>0
                    if ok:
                        for cc in (c-0.02,c+0.02):
                            pass
                        v=val(c,gn,tn)
                        if v<cur-1e-12: cur=v;improved=True;continue
                    arr[i]=old
        for cc in (c-0.01,c+0.01):
            v=val(cc,gn,tn)
            if v<cur-1e-12: cur=v;c=cc;improved=True
        if not improved: step*=0.5
        if step<1e-3: break
    return cur,c*c,gn,tn
for mG,mT in [(4,2),(5,3),(6,3),(7,3),(6,4),(8,4),(10,5),(12,6)]:
    v,c2,gn,tn=optimise(mG,mT)
    print(f"G nodes {mG} T nodes {mT}: {v:.5f} c2={c2:.3f} G={np.round(gn,2)} T={np.round(tn,3)}",flush=True)
