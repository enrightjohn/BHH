import numpy as np, math, sys
rng=np.random.default_rng(12345)
def sim(n,k,reps):
    w=1.0/k
    walk=[];tour=[];Sa2=[];Sh2=[];Sz=[];Sl1=[]
    for _ in range(reps):
        X=rng.random(n);Y=rng.random(n)
        s=np.minimum((Y*k).astype(int),k-1)
        t=np.where(s%2==0,X,1-X)
        order=np.lexsort((t,s))
        Xs,Ys,ss=X[order],Y[order],s[order]
        # augmented list: per strip start, reals, end
        px=[];py=[];st=[]
        idx=np.searchsorted(ss,np.arange(k+1))
        L=0.0;a2=0.0;h2=0.0;l1=0.0;edges=0
        real=[]
        prev=None
        total=0.0
        for j in range(k):
            c=(j+0.5)*w
            x0,x1=(0.0,1.0) if j%2==0 else (1.0,0.0)
            xs=np.concatenate(([x0],Xs[idx[j]:idx[j+1]],[x1]))
            ys=np.concatenate(([c],Ys[idx[j]:idx[j+1]],[c]))
            dx=np.diff(xs);dy=np.diff(ys)
            seg=np.sqrt(dx*dx+dy*dy)
            total+=seg.sum();a2+=(dx*dx).sum();h2+=(dy*dy).sum();l1+=np.abs(dx).sum()+np.abs(dy).sum();edges+=len(seg)
            if prev is not None: total+=abs(c-prev)
            prev=c
            real.append((Xs[idx[j]:idx[j+1]],Ys[idx[j]:idx[j+1]]))
        xend=1.0 if (k-1)%2==0 else 0.0
        total+=math.hypot(xend,(k-1)*w)
        assert edges==n+k
        rx=np.concatenate([r[0] for r in real]);ry=np.concatenate([r[1] for r in real])
        d=np.hypot(np.diff(np.append(rx,rx[0])),np.diff(np.append(ry,ry[0])))
        walk.append(total);tour.append(d.sum());Sa2.append(a2);Sh2.append(h2);Sl1.append(l1)
    return np.mean(walk),np.mean(tour),np.mean(Sa2),np.mean(Sh2),np.mean(Sl1)
def quad(f,N=200001):
    t=np.linspace(0,1,N);y=f(t);return np.trapezoid(y,t)
def exact(n,k):
    w=1.0/k
    A=n*(n-1)*w*quad(lambda t:(1-t)*t*t*(1-w*t)**(n-2)) + 2*n*quad(lambda x:x*x*(1-w*x)**(n-1)) + k*(1-w)**n
    Hint=n*(n-1)*(w**3/6)*quad(lambda t:(1-t)*(1-w*t)**(n-2))
    Hb=2*n*(k*w**3/12)*quad(lambda x:(1-w*x)**(n-1))
    return A,Hint+Hb
c=math.sqrt(2*math.sqrt(3))
print("c",c,"Jensen const",math.sqrt(2/c**2+c**2/6),"L1 const",2/math.sqrt(3))
for n,reps in [(2000,60),(5000,40),(10000,30),(20000,20)]:
    k=2*round(math.sqrt(n)/c/2); w=1/k
    wk,tr,a2,h2,l1=sim(n,k,reps)
    A,H=exact(n,k)
    M=n+k; C=(k-1)*w+math.sqrt(2)
    bJ=math.sqrt(M*(A+H))+C
    # L1 bound: 1/w +? horizontal per strip exactly 1 -> k ; vertical E sum|dy| <= (n-?)...; use sim l1 and formula
    bL1=k + n*w/3 + k*w/2 + C   # k + n w/3 + boundary k*w/4*2 + connectors
    print(f"n={n} k={k} k/sqrt n={k/math.sqrt(n):.4f} 1/c={1/c:.4f}")
    print(f"  sim walk/sqrt n={wk/math.sqrt(n):.4f} shortcut tour/sqrt n={tr/math.sqrt(n):.4f}")
    print(f"  E sum a^2 sim={a2:.2f} formula={A:.2f} | E sum h^2 sim={h2:.3f} formula={H:.3f} bound n w^2/6+w/6={n*w*w/6+w/6:.3f}")
    print(f"  Jensen finite bound/sqrt n={bJ/math.sqrt(n):.4f}  L1 finite bound/sqrt n={bL1/math.sqrt(n):.4f}")
print("--- L1 pieces")
for n in (2000,10000):
    k=2*round(math.sqrt(n)/c/2); w=1/k
    wk,tr,a2,h2,l1=sim(n,k,30)
    print(n,k,"sim sum(|dx|+|dy|)=",l1," predicted k + n w/3 + k w/2 (upper) =",k+n*w/3+k*w/2, " exactly: k + w*(n-ne)/3+ w*ne/2 with ne nonempty<=k")
# optimal c for Jensen & L1 forms with finite constants
import itertools
f=lambda c:math.sqrt(2/c**2+c**2/6)
cs=np.linspace(1,3,200001);print("argmin c^2 Jensen",cs[np.argmin([f(c) for c in cs])]**2, 2*math.sqrt(3))
g=lambda c:1/c+c/3
print("argmin c L1 (w=c/sqrt n: 1/c + c/3)",cs[np.argmin([g(c) for c in cs])]**2, 3, g(math.sqrt(3)))
