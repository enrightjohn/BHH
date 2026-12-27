import numpy as np, math
exec(open('docs/proofs/B2_checks/revBS_walk_check.py').read().split("tot=0")[0])
rng=np.random.default_rng(3)
def succsum(n,k,q,f):
    items=[(strip(k,q[i][1]),1,q[i][0],i,q[i]) for i in range(n)]
    for j in range(k):
        for b in (0,1): items.append((j,2*b,float(b),n+2*j+b,(float(b),cen(k,j))))
    items.sort(key=lambda t:t[:4]); s=0
    for a,b in zip(items,items[1:]):
        if a[0]==b[0]: s+=f(b[4][0]-a[4][0],b[4][1]-a[4][1])
    return s
def edgesum(n,k,q,f):
    S=lambda i:strip(k,q[i][1]); s=0
    for a in range(n):
        for b in range(n):
            if a!=b and S(a)==S(b) and q[a][0]<q[b][0] and all(not(S(c)==S(a) and q[a][0]<q[c][0]<q[b][0]) for c in range(n) if c!=a and c!=b):
                s+=f(q[b][0]-q[a][0],q[b][1]-q[a][1])
    for b in range(n):
        if all(not(S(c)==S(b) and q[c][0]<q[b][0]) for c in range(n) if c!=b): s+=f(q[b][0],q[b][1]-cen(k,S(b)))
    for a in range(n):
        if all(not(S(c)==S(a) and q[a][0]<q[c][0]) for c in range(n) if c!=a): s+=f(1-q[a][0],cen(k,S(a))-q[a][1])
    for j in range(k):
        if all(S(c)!=j for c in range(n)): s+=f(1,0)
    return s
f=lambda t,u:t*t+u*u+abs(u)
bad=0
for _ in range(500):
    n=int(rng.integers(0,9));k=int(rng.integers(1,6))
    q=[tuple(rng.random(2)*[1,1]) for _ in range(n)]
    if _%3==0: q=[(rng.random()*3-1,rng.random()*3-1) for _ in range(n)]  # outside the square too
    assert abs(succsum(n,k,q,f)-edgesum(n,k,q,f))<1e-9
qt=[(0.5,0.1),(0.5,0.12)]
print("ties: succ",succsum(2,1,qt,lambda t,u:1.0),"edge",edgesum(2,1,qt,lambda t,u:1.0))
print("bridge ok")
