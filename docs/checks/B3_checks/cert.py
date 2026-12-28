import numpy as np
from math import sqrt,exp
import sys; sys.path.insert(0,'/tmp/b3')
from optF3 import maj,wGx,c0
from fractions import Fraction
xn=[0,.25,.5,1,2]
yfine=np.linspace(0,c0,200001)
tot=0;E,tail=wGx(xn)
rows=[]
for x,Ei in zip(xn,E):
    v,s=maj(x,2)
    # round coefficients to 1/1000, then lift q0 to guarantee majorant on fine grid
    q=np.round(s,3)
    viol=(np.sqrt(x**2+yfine**2)-(q[0]+q[1]*yfine+q[2]*yfine**2)).max()
    q0=q[0]+max(viol,0)+1e-6; q0=np.ceil(q0*1000)/1000
    q=np.array([q0,q[1],q[2]])
    assert (q[0]+q[1]*yfine+q[2]*yfine**2-np.sqrt(x**2+yfine**2)).min()>=0
    cost=q[0]+q[1]*c0/3+q[2]*0.5
    rows.append((x,q,cost,Ei)); tot+=cost*Ei
    print(f"x={x:5.2f} q=({q[0]:.3f},{q[1]:.3f},{q[2]:.3f}) cost={cost:.5f} E hat={Ei:.5f}")
print("total with rounded certificate",tot+tail, "tail",tail)
