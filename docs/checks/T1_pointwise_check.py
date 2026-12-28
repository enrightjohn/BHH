import itertools, math, random
from fractions import Fraction
random.seed(1)
b = 2*math.sqrt(2)

def tour(P):
    n=len(P)
    if n<=1: return 0.0
    if n==2: return 2*math.dist(P[0],P[1])
    best=1e18
    for perm in itertools.permutations(range(1,n)):
        if perm[0]>perm[-1]: continue
        s=math.dist(P[0],P[perm[0]])+math.dist(P[perm[-1]],P[0])
        for i in range(len(perm)-1): s+=math.dist(P[perm[i]],P[perm[i+1]])
        if s<best: best=s
    return best

def nn(P,i):
    return min(math.dist(P[i],P[j]) for j in range(len(P)) if j!=i)

def gen(n,mode):
    if mode==0: return [(random.random(),random.random()) for _ in range(n)]
    if mode==1: # clustered
        c=[(random.random(),random.random()) for _ in range(2)]
        return [(min(1,max(0,c[random.randrange(2)][0]+random.gauss(0,.01))),min(1,max(0,c[random.randrange(2)][1]+random.gauss(0,.01)))) for _ in range(n)]
    if mode==2: # corners / duplicates
        return [random.choice([(0,0),(1,0),(0,1),(1,1)]) for _ in range(n)]
    if mode==3: # pairs of close points far apart
        pts=[]
        for _ in range(n//2+1):
            c=(random.random(),random.random()); pts+= [c,(min(1,c[0]+1e-3),c[1])]
        return pts[:n]

maxsum=0; viol=0; cnt=0; maxratio=0
for trial in range(1500):
    n=random.randint(2,8); mode=trial%4
    P=gen(n,mode)
    Z=tour(P)
    d=[nn(P,i) for i in range(n)]
    assert sum(x*x for x in d)<=8+1e-9, ("packing",sum(x*x for x in d))
    dl=[Z-tour(P[:i]+P[i+1:]) for i in range(n)]
    for i in range(n):
        assert -1e-9<=dl[i]<=2*d[i]+1e-9, ("G1G2",dl[i],d[i])
        assert dl[i]<=b+1e-9
    s=sum(x*x for x in dl); maxsum=max(maxsum,s); assert s<=32+1e-9
    for _ in range(5):
        a=random.uniform(-30,30)
        for k in range(1,13):
            lhs=sum((a**k-(a-x)**k)**2 for x in dl)
            rhs=32*k*k*(abs(a)+b)**(2*k-2)
            cnt+=1
            if lhs>rhs*(1+1e-12): viol+=1
print("max sum delta^2 over point sets:",maxsum,"(bound 32)")
print("pointwise ineq checks:",cnt,"violations:",viol)

# adversarial deltas: 4 deltas = b (sum sq = 32), others 0; and random in simplex
cnt=viol=0
for _ in range(20000):
    m=random.randint(1,12)
    dl=[random.uniform(0,b) for _ in range(m)]
    s=sum(x*x for x in dl)
    if s>32: dl=[x*math.sqrt(32/s) for x in dl]
    if random.random()<.3: dl=[b]*4
    a=random.uniform(-40,40)
    for k in range(1,16):
        lhs=sum((a**k-(a-x)**k)**2 for x in dl); rhs=32*k*k*(abs(a)+b)**(2*k-2)
        cnt+=1
        if lhs>rhs*(1+1e-12): viol+=1
print("adversarial pointwise checks:",cnt,"violations:",viol)

# induction numerics (exact rational for key inequality)
bad=0
for k in range(2,2001):
    lhs=32*k*k*Fraction(2*k-1,2)**(2*k-2)/Fraction(2)**0  # (k-1/2)^{2k-2}=((2k-1)/2)^{2k-2}
    lhs=32*k*k*Fraction(2*k-1,2*1)**(2*k-2)/Fraction(2)**0
    # careful: ((2k-1)/2)^{2k-2} = Fraction(2k-1,2)**(2k-2)
    rhs=49*(Fraction(k)**(2*k)-Fraction(k-1)**(2*k))
    lhs=32*k*k*(Fraction(2*k-1,2)**(2*k-2))
    if lhs>rhs: bad+=1
print("key inequality 32k^2(k-1/2)^(2k-2) <= 49(k^2k-(k-1)^2k), k=2..2000: violations",bad)
# (1-1/k)^{2k} <= 1/4
print("max (1-1/k)^{2k}, k>=2:",max((1-1/k)**(2*k) for k in range(2,5000)))
# recursion iterate
N=4*math.sqrt(2); worst=N/1
for k in range(2,400):
    # N_k = (N^{2k} + 32 k^2 (N+b)^{2k-2})^{1/2k}, in logs
    lo=2*k*math.log(N); hi=math.log(32*k*k)+(2*k-2)*math.log(N+b)
    M=max(lo,hi); N=math.exp((M+math.log(math.exp(lo-M)+math.exp(hi-M)))/(2*k))
    worst=max(worst,N/k); assert N<=7*k
print("recursion N_k/k max over k<=400:",worst, " N_2^4 =",None)
N1=4*math.sqrt(2); print("E a^4 bound:",N1**4+128*(N1+b)**2)
# tail constant check: 4*2^{-t/7} >= (7k/t)^{2k} with k=floor(t/14)
bad=0
for i in range(1,100000):
    t=i*0.01
    k=int(t//14)
    val = 1.0 if k==0 else (7*k/t)**(2*k)
    if val>4*2**(-t/7)+1e-12: bad+=1
print("tail rounding violations:",bad)
# MC moments n=7 uniform
random.seed(5); Zs=[tour(gen(7,0)) for _ in range(1500)]
m=sum(Zs)/len(Zs); print("MC n=7: E a^2",sum((z-m)**2 for z in Zs)/len(Zs),"E a^4",sum((z-m)**4 for z in Zs)/len(Zs))
