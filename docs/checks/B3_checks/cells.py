import numpy as np
from math import exp
def Gcell(a,b):
    """P and E[G^2;cell] for Exp(1), cell [a,b)"""
    eb=0.0 if b==np.inf else np.exp(-b)
    P=np.exp(-a)-eb
    m2=lambda u: 0.0 if u==np.inf else np.exp(-u)*(u*u+2*u+2)
    return P,m2(a)-m2(b),(lambda u: 0.0 if u==np.inf else np.exp(-u)*(u+1))(a)-(lambda u: 0.0 if u==np.inf else np.exp(-u)*(u+1))(b)
def Tcell(a,b):
    """tri density 2(1-t): P, E[T^2;cell]"""
    P=(2*b-b*b)-(2*a-a*a)
    m2=(2*b**3/3-b**4/2)-(2*a**3/3-a**4/2)
    return P,m2
def bound(c,gth,tth):
    gth=list(gth)+[np.inf]; tth=list(tth)+[1.0]
    tot=0
    for i in range(len(gth)-1):
        Pg,M2g,_=Gcell(gth[i],gth[i+1])
        for j in range(len(tth)-1):
            Pt,M2t=Tcell(tth[j],tth[j+1])
            P=Pg*Pt; E2=(M2g*Pt)/c**2+c**2*(Pg*M2t)
            tot+=np.sqrt(P*E2)
    return tot
def opt(gth,tth):
    cs=np.linspace(1.3,2.3,201); v=[bound(c,gth,tth) for c in cs]; i=int(np.argmin(v)); return v[i],cs[i]
print("no cells",opt([0],[0]))
for gth,tth in [([0,1],[0]),([0,1,2],[0]),([0,0.5,1,2,3],[0]),([0,0.5,1,1.5,2,3,4,6],[0]),
  ([0,1,2],[0,0.5]),([0,0.5,1,2,3],[0,0.5]),([0,0.25,0.5,1,1.5,2,3,4,6],[0,0.25,0.5,0.75]),
  (list(np.arange(0,12,0.5)),[0,0.25,0.5,0.75]),(list(np.arange(0,14,0.25)),list(np.arange(0,1,0.125)))]:
    v,c=opt(gth,tth); print(len(gth),len(tth),f"{v:.5f} c2={c*c:.3f}")
