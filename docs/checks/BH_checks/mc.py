import numpy as np, math
rng=np.random.default_rng(7)
exec(open('/tmp/bhr/lim.py').read().split("cden=")[0])
def Afun(j,x):
    r=qTab[0][j]
    for i in range(4): r+=slope[j][i]*(max(x-nodeX[i],0)-max(x-nodeX[i+1],0))
    return r+(max(x-2,0) if j==0 else 0)
def mk(n):
    s=math.sqrt(n)
    def fH(t,u):
        return Afun(0,s*t)/s+Afun(1,s*t)*abs(u)+Afun(2,s*t)*s*u*u
    return fH
def Hb(n,k):
    s=math.sqrt(n)
    lam=lambda m:(n-m)/(k*s); dc=lambda j:s**j/n
    Y=lambda j:[1/k,1/(3*k*k),1/(6*k**3)][j]; Yc=lambda j:[1,1/(4*k),1/(12*k*k)][j]
    return n*(n-1)*sum(dc(j)*Jc(j,lam(2))*Y(j) for j in range(3))+2*n*sum(dc(j)*Jc(j,lam(1))*Yc(j) for j in range(3))+k*(1-1/k)**n*(2.001+s)/s
def esum(q,k,f,dE=False):
    n=len(q); tot=0
    strips={}
    for x,y in q:
        j=min(int(math.floor(k*y)),k-1); strips.setdefault(j,[]).append((x,y))
    tot+= (k-len(strips))*f(1,0)
    for j,l in strips.items():
        l.sort(); c=(j+.5)/k
        tot+=f(l[0][0],l[0][1]-c)+f(1-l[-1][0],c-l[-1][1])
        for a,b in zip(l,l[1:]): tot+=f(b[0]-a[0],b[1]-a[1])
    return tot
for n in [4,5,6,10,30,100,400]:
    k=max(1,math.ceil(math.sqrt(n)/1.75)); fH=mk(n); T=4000 if n<=100 else 1000
    vals=[];bad=0
    for _ in range(T):
        p=rng.random((n,2)); 
        q=[]
        for x,y in p:
            j=min(int(math.floor(k*y)),k-1); q.append((x if j%2==0 else 1-x,y))
        e=esum(q,k,fH); d=esum(q,k,lambda t,u:math.hypot(t,u)); vals.append(e)
        if e<d-1e-12: bad+=1
    print(n,k,"E fH=",np.mean(vals),"+-",np.std(vals)/math.sqrt(T),"Hbound=",Hb(n,k),"fH<dE viol",bad)
