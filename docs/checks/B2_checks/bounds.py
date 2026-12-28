import numpy as np, math
def quad(f,N=400001):
    t=np.linspace(0,1,N);return np.trapezoid(f(t),t)
def exactAH(n,k):
    w=1.0/k
    A=n*(n-1)*w*quad(lambda t:(1-t)*t*t*(1-w*t)**(n-2)) + 2*n*quad(lambda x:x*x*(1-w*x)**(n-1)) + k*(1-w)**n
    H=n*(n-1)*(w**3/6)*quad(lambda t:(1-t)*(1-w*t)**(n-2)) + 2*n*(k*w**3/12)*quad(lambda x:(1-w*x)**(n-1))
    return A,H
def closedAH(n,k):
    w=1.0/k
    A=2*k*k*n*(n-1)/(n-2)**3 + 4*n*k**3/(n-1)**3 + k*math.exp(-n/k)
    H=n*(n-1)*w*w/(6*(n-2)) + n*w/(6*(n-1))
    return A,H
c=math.sqrt(2*math.sqrt(3)); C=1+math.sqrt(2)
print("closed form limit (4/3)^(1/4) =",(4/3)**0.25)
print("n, k, exactA,closedA, exactH,closedH, finite bound/sqrt n (closed), L1 closed bound/sqrt n")
for n in [100,1000,2000,10000,20000,10**5,10**6,10**8,10**10]:
    k=math.ceil(math.sqrt(n)/c); w=1/k
    if n<=20000:
        A,H=exactAH(n,k)
    else: A,H=float('nan'),float('nan')
    cA,cH=closedAH(n,k)
    if n<=20000: assert cA>=A-1e-9 and cH>=H-1e-9,(n,A,cA,H,cH)
    bJ=(math.sqrt((n+k)*(cA+cH))+C)/math.sqrt(n)
    # L1: k + n(n-1)w/(3(n-2)) + 2*(k w/4)(n/(n-1)) + C
    bL=(k+n*(n-1)*w/(3*(n-2))+ 0.5*n/(n-1) + C)/math.sqrt(n)
    print(n,k,round(A,4),round(cA,4),round(H,4),round(cH,4),round(bJ,4),round(bL,4))
