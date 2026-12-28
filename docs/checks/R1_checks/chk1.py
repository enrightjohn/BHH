import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mst import *
import random, math
rng=random.Random(1)
def gen(kind,n):
    if kind=='unif': return [(rng.random(),rng.random()) for _ in range(n)]
    if kind=='grid':
        k=max(2,int(math.sqrt(n))+1); return [(rng.randrange(k),rng.randrange(k)) for _ in range(n)]
    if kind=='dup':
        base=[(rng.random(),rng.random()) for _ in range(max(2,n//3))]
        return [rng.choice(base) for _ in range(n)]
    if kind=='hex':
        pts=[(0.0,0.0)]
        for r in range(1,3):
            for k in range(6*r):
                # ring points of hex lattice
                pass
        # hex lattice patch
        P=[]
        for a in range(-3,4):
            for b in range(-3,4):
                x=a+0.5*b; y=b*math.sqrt(3)/2
                if x*x+y*y<=9.01: P.append((x,y))
        rng.shuffle(P); return P[:n]
    if kind=='clust':
        cs=[(rng.random(),rng.random()) for _ in range(3)]
        return [(c[0]+0.01*rng.gauss(0,1),c[1]+0.01*rng.gauss(0,1)) for c in [rng.choice(cs) for _ in range(n)]]
    if kind=='star':  # centre plus 6 or 7 at radius 1 with slight perturbation
        k=rng.choice([5,6,7,8]); 
        P=[(0.0,0.0)]+[(math.cos(2*math.pi*i/k+rng.uniform(-.05,.05)),math.sin(2*math.pi*i/k+rng.uniform(-.05,.05))) for i in range(k)]
        P+= [(rng.uniform(-3,3),rng.uniform(-3,3)) for _ in range(rng.randrange(0,6))]
        return P
tol=1e-9
stats={}
viol={'ins':0,'del6':0,'del4':0,'pair':0,'deg':0}
maxratio=0; maxratio_del=0; cnt=0
for kind in ['unif','grid','dup','hex','clust','star']:
    mx=0; mxins=0; maxdeg=0
    for trial in range(1500):
        n=rng.randrange(3,16)
        pts=gen(kind,n); n=len(pts)
        if n<3: continue
        j=rng.randrange(n)
        rest=pts[:j]+pts[j+1:]
        d=nn(pts,j)
        M=mst(pts); Mr=mst(rest)
        cnt+=1
        # insertion: M(x) <= M(rest)+d
        if M>Mr+d+tol: viol['ins']+=1
        # deletion
        if Mr>M+6*d+tol: viol['del6']+=1
        if Mr>M+4*d+tol: viol['del4']+=1
        if d>1e-12: mx=max(mx,(Mr-M)/d)
        mxins=max(mxins,(M-Mr)/d if d>1e-12 else 0)
        # structural claims on a random-tie-break MST
        W,E=kruskal(pts,rng)
        assert abs(W-M)<1e-8
        N=[(a if b==j else b) for (a,b,w) in E if j in (a,b)]
        Npos=[u for u in N if dist(pts[u],pts[j])>1e-12]
        if d>1e-12: maxdeg=max(maxdeg,len(N))
        if len(Npos)>6: viol['deg']+=1
        for a in range(len(Npos)):
            for b in range(a+1,len(Npos)):
                u,v=Npos[a],Npos[b]
                if dist(pts[u],pts[v])<max(dist(pts[u],pts[j]),dist(pts[v],pts[j]))-tol: viol['pair']+=1
    print(kind,'sup (M(x_-j)-M(x))/d =',round(mx,4),' sup (M(x)-M(x_-j))/d =',round(mxins,4),' max deg (d>0)=',maxdeg)
print(cnt,viol)
