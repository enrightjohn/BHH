import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mst import *
import random, math
rng=random.Random(11)
def snake(m,a,u): return a*m+(u if a%2==0 else m-1-u)
worst=0; worstlink=0
for trial in range(4000):
    m=rng.randrange(1,6); n=rng.randrange(1,40)
    cells=[(a,u) for a in range(m) for u in range(m)]
    mode=rng.choice(['rand','few','sparse'])
    if mode=='few': pool=rng.sample(cells,min(len(cells),3))
    elif mode=='sparse': pool=rng.sample(cells,min(len(cells),max(1,len(cells)//3)))
    else: pool=cells
    c=[rng.choice(pool) for _ in range(n)]
    pts=[]
    for (a,u) in c:
        cx,cy=(a+.5)/m,(u+.5)/m
        th=rng.uniform(0,2*math.pi); r=math.sqrt(2)/(2*m)*(1 if rng.random()<.5 else math.sqrt(rng.random()))
        pts.append((cx+r*math.cos(th),cy+r*math.sin(th)))
    M=mst(pts)
    S=0
    groups={}
    for i,cc in enumerate(c): groups.setdefault(cc,[]).append(i)
    for cc,idx in groups.items(): S+=mst([pts[i] for i in idx])
    # snake-ordered representative links
    order=sorted(groups,key=lambda cc:snake(m,*cc))
    reps=[pts[groups[cc][0]] for cc in order]
    link=sum(dist(reps[k],reps[k+1]) for k in range(len(reps)-1))
    # build the actual connected graph weight: sum of cell MSTs + link >= MST
    assert M<=S+link+1e-9, (M,S,link)
    worst=max(worst,(M-S)/m)
    worstlink=max(worstlink,link/m)
print('max (M - sum cells)/m =',worst,' <= 1+sqrt2 =',1+math.sqrt(2),'; max link/m =',worstlink)
