import numpy as np, math
rng=np.random.default_rng(3)
def prim(P):
    n=len(P)
    if n<2: return 0.0
    inT=np.zeros(n,bool); inT[0]=True
    d=np.hypot(P[:,0]-P[0,0],P[:,1]-P[0,1]); W=0.0
    for _ in range(n-1):
        dd=np.where(inT,np.inf,d); k=int(np.argmin(dd)); W+=dd[k]; inT[k]=True
        d=np.minimum(d,np.hypot(P[:,0]-P[k,0],P[:,1]-P[k,1]))
    return W
# (1) growth of a(n)=E MST_n, variance
print('n, a(n)/sqrt n, Var MST_n')
for n in [10,40,160,640,1280]:
    reps=300 if n<=640 else 100
    v=np.array([prim(rng.random((n,2))) for _ in range(reps)])
    print(n, round(v.mean()/math.sqrt(n),4), round(v.var(),4))
# (2) increments along a path and block sums, deletion bound with j = last
bad=0; mxr=0
for t in range(30):
    P=rng.random((400,2)); M=[prim(P[:l]) for l in range(0,401)]
    for l in range(2,400):
        d=np.min(np.hypot(P[:l,0]-P[l,0],P[:l,1]-P[l,1]))
        inc=abs(M[l+1]-M[l]); 
        if inc>6*d+1e-9: bad+=1
        mxr=max(mxr,inc/d)
print('increment violations of |M_{l+1}-M_l|<=6 d:',bad,' max ratio',round(mxr,3))
# (3) E d^2 (n-1) and E d^2 constant and  block-sum second moment
k=300; ds=[]
for t in range(4000):
    P=rng.random((k+1,2)); ds.append(np.min(np.hypot(P[:k,0]-P[k,0],P[:k,1]-P[k,1]))**2)
print('(n-1)E d^2 =',round(np.mean(ds)*k,3),' (P1 bound 8)')
# (4) global Lipschitz of a(n): estimate a(n) on grid with common random numbers (increments of one sequence)
A=np.zeros(301)
R=400
for t in range(R):
    P=rng.random((301,2))
    # incremental MST via Prim restarts is costly; use prim on prefixes at selected sizes
    pass
