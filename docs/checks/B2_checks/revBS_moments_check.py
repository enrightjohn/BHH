import numpy as np, math
exec(open('docs/checks/B2_checks/revBS_walk_check.py').read().split("tot=0")[0])
rng=np.random.default_rng(7)
def sums(n,k,q):
    # q in Phi coords; successor pairs within strip
    items=[]
    for i in range(n): items.append((strip(k,q[i][1]),1,q[i][0],i,q[i]))
    for j in range(k):
        for b in (0,1): items.append((j,2*b,float(b),n+2*j+b,(float(b),cen(k,j))))
    items.sort(key=lambda t:t[:4])
    V=Z=0.0;c=0
    for a,b in zip(items,items[1:]):
        if a[0]==b[0]:
            dt=b[4][0]-a[4][0];dy=b[4][1]-a[4][1];V+=abs(dy);Z+=dt*dt+dy*dy;c+=1
    return V,Z,c
def quad(g,m=200001):
    t=np.linspace(0,1,m); return np.trapezoid(g(t),t)
def exact(n,k):
    w=1/k
    J1=quad(lambda t:(1-t)*(1-t*w)**(n-2)); J2=quad(lambda t:(1-t*w)**(n-1))
    K2=quad(lambda t:(1-t)*t**2*(1-t*w)**(n-2)); K2p=quad(lambda t:t**2*(1-t*w)**(n-1))
    EV=n*(n-1)*J1/(3*k**2)+2*n*J2/(4*k)
    A=n*(n-1)*K2/k+2*n*K2p+k*(1-w)**n
    H=n*(n-1)*J1/(6*k**3)+2*n*J2/(12*k**2)
    Vs=n*(n-1)/(3*k*(n-2))+n/(2*(n-1))
    As=2*k*k*n*(n-1)/(n-2)**3+4*n*k**3/(n-1)**3+k*math.exp(-n/k)
    Hs=n*(n-1)/(6*k*k*(n-2))+n/(6*k*(n-1))
    return EV,A+H,Vs,As+Hs,J1,k/(n-2),J2,k/(n-1),K2,2*k**3/(n-2)**3,K2p,2*k**3/(n-1)**3
for (n,k) in [(3,1),(3,2),(4,1),(5,3),(10,2),(30,4),(60,7),(200,10)]:
    R=2000 if n<100 else 600
    Vs=[];Zs=[]
    for _ in range(R):
        q=[tuple(rng.random(2)) for _ in range(n)]
        V,Z,c=sums(n,k,q); assert c==n+k; Vs.append(V);Zs.append(Z)
    ex=exact(n,k)
    se=np.std(Vs)/math.sqrt(R); sz=np.std(Zs)/math.sqrt(R)
    print(n,k,"EV mc %.4f+-%.4f exact %.4f V* %.4f | EZ mc %.4f+-%.4f exact %.4f A*+H* %.4f"%(np.mean(Vs),se,ex[0],ex[2],np.mean(Zs),sz,ex[1],ex[3]))
    assert ex[0]<=ex[2]+1e-9 and ex[1]<=ex[3]+1e-9 and ex[4]<=ex[5] and ex[6]<=ex[7] and ex[8]<=ex[9] and ex[10]<=ex[11]
# E L (brute) vs finite bounds for n=3..7
for (n,k) in [(3,1),(3,2),(4,2),(5,2),(6,3),(7,3)]:
    Ls=[opt([tuple(rng.random(2)) for _ in range(n)]) for _ in range(1500)]
    ex=exact(n,k)
    BL=k+ex[2]+1+math.sqrt(2); BJ=math.sqrt((n+k)*ex[3])+1+math.sqrt(2)
    print(n,k,"E L %.3f  L1 bound %.3f  J bound %.3f"%(np.mean(Ls),BL,BJ)); assert np.mean(Ls)<BL and np.mean(Ls)<BJ
# limits
for c in (1.0,math.sqrt(3),math.sqrt(2*math.sqrt(3))):
    n=10**10
    k=math.ceil(math.sqrt(n)/c)
    Vs_=n*(n-1)/(3*k*(n-2))+n/(2*(n-1))
    bL=(k+Vs_+1+math.sqrt(2))/math.sqrt(n)
    As=2*k*k*n*(n-1)/(n-2)**3+4*n*k**3/(n-1)**3+(k*math.exp(-n/k))
    Hs=n*(n-1)/(6*k*k*(n-2))+n/(6*k*(n-1))
    bJ=(math.sqrt((n+k)*(As+Hs))+1+math.sqrt(2))/math.sqrt(n)
    print("c",c,"bL",bL,"lim",1/c+c/3,"bJ",bJ,"lim",math.sqrt(2/c**2+c**2/6))
