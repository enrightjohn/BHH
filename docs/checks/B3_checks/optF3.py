import numpy as np
from math import exp,sqrt
import sys; sys.path.insert(0,'/tmp/b3')
from lp import solve_lp
c0=sqrt(3.0)
yp=np.linspace(0,c0,1201)
def wGx(xn):
    """E hat_i(X), X=G/c0, G~Exp(1): density c0 e^{-c0 x}; nodes xn; last hat saturates; returns weights and E[(X-x_N)+]"""
    n=len(xn); E=np.zeros(n); lam=c0
    e=lambda a: exp(-lam*a)
    for i in range(n-1):
        a,b=xn[i],xn[i+1]; h=b-a
        # int_a^b (b-x) lam e^{-lam x} dx = (b-a) e^{-lam a} - (e^{-lam a}-e^{-lam b})/lam
        Ia=((b-a)*e(a)-(e(a)-e(b))/lam)/h
        Ib=(e(a)-e(b))-Ia
        E[i]+=Ia;E[i+1]+=Ib
    E[-1]+=e(xn[-1])
    tail=e(xn[-1])/lam   # E (X-x_N)+
    return E,tail
def maj(x,d):
    A=np.stack([yp**j for j in range(d+1)],1); b=np.sqrt(x**2+yp**2)
    mom=np.array([1.0]+[ (c0**j)*2.0/((j+1)*(j+2)) for j in range(1,d+1)])
    x0=np.zeros(d+1); x0[0]=b.max()+1
    sol=solve_lp(mom,A,b,set(range(d+1)),x0)
    return mom@sol,sol
def val(xn,d):
    E,tail=wGx(xn); vs=[maj(x,d)[0] for x in xn]
    return float(np.dot(E,vs)+tail)
if __name__=="__main__":
    for d in (2,3):
        for xn in ([0,.25,.5,1,2],[0,.25,.5,1,1.5,2.5],[0,.2,.4,.7,1,1.5,2.5],[0,.5,1,2],[0,.25,.5,.75,1,1.5,2,3]):
            print(d,xn,f"{val(xn,d):.5f}",flush=True)
