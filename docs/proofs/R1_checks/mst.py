import numpy as np, random, math
def dist(p,q): return math.hypot(p[0]-q[0],p[1]-q[1])
def kruskal(pts, rng=None):
    """returns (weight, edges) of an MST; random tie-breaking if rng given. Exact on integer grids via rounding key."""
    n=len(pts)
    es=[(dist(pts[i],pts[j]),i,j) for i in range(n) for j in range(i+1,n)]
    if rng is None: es.sort()
    else:
        tie={}
        es=[(round(w,9), rng.random(), w,i,j) for (w,i,j) in es]
        es.sort(); es=[(w,i,j) for (_,_,w,i,j) in es]
    par=list(range(n))
    def f(a):
        while par[a]!=a:
            par[a]=par[par[a]]; a=par[a]
        return a
    W=0.0; E=[]
    for w,i,j in es:
        a,b=f(i),f(j)
        if a!=b:
            par[a]=b; W+=w; E.append((i,j,w))
    return W,E
def mst(pts):
    return kruskal(pts)[0] if len(pts)>1 else 0.0
def nn(pts,j):
    return min(dist(pts[j],pts[m]) for m in range(len(pts)) if m!=j)
