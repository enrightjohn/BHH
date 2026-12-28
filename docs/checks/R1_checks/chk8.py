import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mst import *
import random, math
rng=random.Random(9); bad=0; mn=9
for t in range(6000):
    k=rng.choice(['u','g','d'])
    n=rng.randrange(2,18)
    if k=='u': pts=[(rng.random(),rng.random()) for _ in range(n)]
    elif k=='g': pts=[(rng.randrange(4),rng.randrange(4)) for _ in range(n)]
    else:
        b=[(rng.random(),rng.random()) for _ in range(3)]; pts=[rng.choice(b) for _ in range(n)]
    N=sum(nn(pts,i) for i in range(n)); M=mst(pts)
    if M<N/2-1e-9: bad+=1
    if N>1e-9: mn=min(mn,M/N)
    # MST<=OPT<=2MST sanity for n<=7 brute force
    if n<=7:
        import itertools
        best=min(sum(dist(pts[p[i]],pts[p[(i+1)%n]]) for i in range(n)) for p in itertools.permutations(range(n))) if n>=2 else 0
        if not (M<=best+1e-9 and best<=2*M+1e-9): bad+=1
print('MST >= N/2 and MST<=OPT<=2MST violations:',bad,' min MST/N =',round(mn,3))
