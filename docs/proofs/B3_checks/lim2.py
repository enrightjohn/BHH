import numpy as np
from numpy.polynomial.legendre import leggauss
def comp(a,b,n,m):
    x,w=leggauss(m); xs=[];ws=[]
    e=np.linspace(a,b,n+1)
    for i in range(n):
        xs.append((x+1)/2*(e[i+1]-e[i])+e[i]); ws.append(w/2*(e[i+1]-e[i]))
    return np.concatenate(xs),np.concatenate(ws)
def f(c,ng=60,nt=20,m=16):
    g,wg=comp(0,50,ng*4,m); t,wt=comp(0,1,nt,m)
    v=np.sqrt(g[:,None]**2/c**2+c**2*t[None,:]**2)
    return (wg*np.exp(-g))@v@(wt*2*(1-t))
for a in [(30,10,8),(60,20,16),(120,40,16)]:
    print(a,f(1.734,*a),f(np.sqrt(3.0),*a))
from math import sqrt
# minimize
cs=np.linspace(1.6,1.9,301); v=[f(c) for c in cs]; i=int(np.argmin(v)); print(cs[i],cs[i]**2,v[i])
# golden refine
lo,hi=cs[max(i-2,0)],cs[min(i+2,300)]
for _ in range(60):
    m1=lo+(hi-lo)*0.382;m2=lo+(hi-lo)*0.618
    if f(m1)<f(m2):hi=m2
    else:lo=m1
print("opt c",lo,"c2",lo**2,"val",f(lo),"f(c^2=3)",f(sqrt(sqrt(3.0)**1)))
