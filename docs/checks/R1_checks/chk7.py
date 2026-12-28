import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mst import *
import random, math
rng=random.Random(2)
# explicit hub construction H' = (T - j) + {u m0 : u in N \ m0}; check connected and weight bound
def comps(n,edges,skip):
    par=list(range(n))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for a,b in edges:
        if a!=skip and b!=skip: par[f(a)]=f(b)
    return f
bad=0; degmax=0; tot=0
cfgs=[]
hexc=[(0.0,0.0)]+[(math.cos(math.pi*k/3),math.sin(math.pi*k/3)) for k in range(6)]
for t in range(3000):
    kind=rng.choice(['rand','hex','grid','dup'])
    if kind=='hex': pts=list(hexc)+[(rng.uniform(-2,2),rng.uniform(-2,2)) for _ in range(rng.randrange(0,3))]
    elif kind=='grid': pts=[(rng.randrange(4),rng.randrange(4)) for _ in range(rng.randrange(4,14))]
    elif kind=='dup':
        b=[(rng.random(),rng.random()) for _ in range(4)]; pts=[rng.choice(b) for _ in range(rng.randrange(4,12))]
    else: pts=[(rng.random(),rng.random()) for _ in range(rng.randrange(3,14))]
    n=len(pts)
    if n<3: continue
    j=0 if kind=='hex' else rng.randrange(n)
    W,E=kruskal(pts,rng)
    N=[(a if b==j else b) for (a,b,w) in E if j in (a,b)]
    d=nn(pts,j); m0=min((m for m in range(n) if m!=j),key=lambda m:dist(pts[m],pts[j]))
    edges=[(a,b) for (a,b,w) in E if j not in (a,b)]+[(u,m0) for u in N if u!=m0]
    f=comps(n,edges,j)
    roots={f(v) for v in range(n) if v!=j}
    wH=sum(dist(pts[a],pts[b]) for a,b in edges)
    tot+=1
    if len(roots)!=1: bad+=1
    if wH>W+len([u for u in N if u!=m0])*d+1e-9: bad+=1
    if d>1e-12:
        degmax=max(degmax,len(N))
        if len(N)>6: bad+=1
    if wH< mst(pts[:j]+pts[j+1:])-1e-9: bad+=1   # H' is a connected graph on x_-j so weight >= MST(x_-j)
print('hub construction checks',tot,'violations',bad,'max |N| when d>0:',degmax)
