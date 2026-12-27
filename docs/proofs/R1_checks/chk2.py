import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mst import *
import random, math
rng=random.Random(5)
def ratio(pts):
    d=nn(pts,0)
    if d<1e-9: return -9
    return (mst(pts[1:])-mst(pts))/d
best=0
for rs in range(25):
    n=rng.randrange(4,10)
    pts=[(0.0,0.0)]+[(rng.uniform(-2,2),rng.uniform(-2,2)) for _ in range(n-1)]
    r=ratio(pts); s=0.5
    for it in range(4000):
        q=list(pts); i=rng.randrange(1,n); q[i]=(q[i][0]+rng.gauss(0,s),q[i][1]+rng.gauss(0,s))
        rr=ratio(q)
        if rr>r: pts,r=q,rr
        if it%1000==999: s*=0.5
    best=max(best,r)
print('hill-climbed sup of (M(x_-j)-M(x))/d_j :',best)
# reverse direction: (M(x)-M(x_-j))/d
best2=0
def ratio2(pts):
    d=nn(pts,0)
    if d<1e-9: return -9
    return (mst(pts)-mst(pts[1:]))/d
for rs in range(15):
    n=rng.randrange(4,10)
    pts=[(0.0,0.0)]+[(rng.uniform(-2,2),rng.uniform(-2,2)) for _ in range(n-1)]
    r=ratio2(pts); s=0.5
    for it in range(3000):
        q=list(pts); i=rng.randrange(1,n); q[i]=(q[i][0]+rng.gauss(0,s),q[i][1]+rng.gauss(0,s))
        rr=ratio2(q)
        if rr>r: pts,r=q,rr
        if it%1000==999: s*=0.5
    best2=max(best2,r)
print('hill-climbed sup of (M(x)-M(x_-j))/d_j :',best2)
