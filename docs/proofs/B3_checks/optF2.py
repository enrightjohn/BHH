import numpy as np
from math import exp
import sys; sys.path.insert(0,'/tmp/b3')
from chord2 import wG
from lp import solve_lp
ys=np.linspace(0,1,801)
def maj(g,c,d):
    A=np.stack([ys**j for j in range(d+1)],1); b=np.sqrt(g**2/c**2+c**2*ys**2)
    cost=np.array([2.0/((j+1)*(j+2)) for j in range(d+1)])
    x0=np.zeros(d+1); x0[0]=b.max()+1
    x=solve_lp(cost,A,b,set(range(d+1)),x0)
    return cost@x
def val(c,gn,d):
    vals=np.array([maj(g,c,d) for g in gn]); return (vals*wG(gn)).sum()+exp(-gn[-1])/c
fine=list(np.arange(0,8.01,0.25))
for d in (1,2,3,4):
    for name,gn in (("5 nodes",[0,.5,1,2,4]),("fine",fine)):
        cs=np.linspace(1.6,1.85,6); v=[val(c,gn,d) for c in cs]; i=int(np.argmin(v))
        print(f"T degree {d}, G {name}: {v[i]:.5f} at c2={cs[i]**2:.3f}",flush=True)
