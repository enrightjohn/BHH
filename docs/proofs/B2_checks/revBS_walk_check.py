import numpy as np, itertools, math
rng=np.random.default_rng(1)
def strip(k,y): return min(max(int(math.floor(k*y)),0),k-1)
def cen(k,j): return (j+.5)/k
def tau(k,p): return p[0] if strip(k,p[1])%2==0 else 1-p[0]
def Phi(k,p): return (tau(k,p),p[1])
def d(a,b): return math.hypot(a[0]-b[0],a[1]-b[1])
def opt(pts):
    n=len(pts)
    if n<=1: return 0.0
    if n==2: return 2*d(pts[0],pts[1])
    best=1e18
    for perm in itertools.permutations(range(1,n)):
        o=(0,)+perm
        L=sum(d(pts[o[i]],pts[o[(i+1)%n]]) for i in range(n))
        best=min(best,L)
    return best
def aug(k,p):
    n=len(p); q=[Phi(k,x) for x in p]
    items=[]  # (strip,rank,tau,idx, planepos, phi-coord)
    for i in range(n):
        items.append((strip(k,q[i][1]),1,q[i][0],i,p[i],q[i]))
    for j in range(k):
        for b in (0,1):
            qq=(float(b),cen(k,j))
            items.append((j,2*b,qq[0],n+2*j+b,Phi(k,qq),qq))
    items.sort(key=lambda t:(t[0],t[1],t[2],t[3]))
    return items
def check(n,k,p):
    items=aug(k,p); N=len(items)
    # successor pairs within strip
    succ=0; cnt=0; absdt=0.0
    for a,b in zip(items,items[1:]):
        if a[0]==b[0]:
            cnt+=1
            dt=b[5][0]-a[5][0]; dy=b[5][1]-a[5][1]
            assert abs(d(a[4],b[4])-math.hypot(dt,dy))<1e-9
            succ+=math.hypot(dt,dy); absdt+=abs(dt)
        else:
            assert a[1]==2 and b[1]==0 and b[0]==a[0]+1
            assert abs(d(a[4],b[4])-1/k)<1e-9
    wrap=d(items[-1][4],items[0][4])
    walk=sum(d(a[4],b[4]) for a,b in zip(items,items[1:]))+wrap
    L=opt(p)
    assert L<=walk+1e-9
    assert L<=succ+(1-1/k)+math.sqrt(2)+1e-9,(L,succ)
    assert cnt==n+k,(cnt,n,k)
    inside=all(0<=x[0]<=1 and 0<=x[1]<=1 for x in p)
    if inside: assert abs(absdt-k)<1e-9
    assert wrap<=math.sqrt(2)+1e-9
    # L1 pointwise
    V=0.0
    for a,b in zip(items,items[1:]):
        if a[0]==b[0]: V+=abs(b[5][1]-a[5][1])
    assert L<=k+V+1+math.sqrt(2)+1e-9
    Z=0.0
    for a,b in zip(items,items[1:]):
        if a[0]==b[0]: Z+=(b[5][0]-a[5][0])**2+(b[5][1]-a[5][1])**2
    assert L<=math.sqrt((n+k)*Z)+1+math.sqrt(2)+1e-9
    return True
tot=0
for trial in range(1500):
    n=int(rng.integers(0,8)); k=int(rng.integers(1,6))
    mode=trial%4
    if mode==0: p=[tuple(rng.random(2)) for _ in range(n)]
    elif mode==1: p=[(float(rng.integers(0,3))/2,float(rng.integers(0,3))/2) for _ in range(n)]   # duplicates, boundary y=0,.5,1
    elif mode==2: p=[(float(rng.integers(0,k+1))/k,float(rng.integers(0,k+1))/k) for _ in range(n)]  # strip boundaries
    else: p=[(float(rng.integers(0,2)),float(rng.integers(0,2))) for _ in range(n)]
    check(n,k,p); tot+=1
print("lemma D chain ok on",tot,"instances")
# outside the square (Lemma D claims all p)
for trial in range(300):
    n=int(rng.integers(0,6)); k=int(rng.integers(1,5))
    p=[tuple(rng.normal(size=2)*1.5) for _ in range(n)]
    items=aug(k,p); L=opt(p)
    succ=sum(math.hypot(b[5][0]-a[5][0],b[5][1]-a[5][1]) for a,b in zip(items,items[1:]) if a[0]==b[0])
    assert L<=succ+(1-1/k)+math.sqrt(2)+1e-9
    cnt=sum(1 for a,b in zip(items,items[1:]) if a[0]==b[0]); assert cnt==n+k
print("outside-square lemma D ok")
# constants
print("sum tau gaps = k, count n+k asserted above")
cs=np.linspace(0.5,6,2000001)
f1=1/cs+cs/3; print("L1 min c^2",cs[f1.argmin()]**2,f1.min(),2/math.sqrt(3))
f2=np.sqrt(2/cs**2+cs**2/6); print("J min c^2",cs[f2.argmin()]**2,f2.min(),(4/3)**.25, 2*math.sqrt(3))
