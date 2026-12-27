import math
nodeX=[0,.25,.5,1,2.]
qTab=[[1e-3,1,0],[.251,.543,.241],[.501,.289,.333],[1.001,.091,.325],[2.001,.017,.220]]
slope=[[(qTab[i+1][j]-qTab[i][j])/(nodeX[i+1]-nodeX[i]) for i in range(4)] for j in range(3)]
def Jc(j,l):
    r=qTab[0][j]/l
    for i in range(4): r+=slope[j][i]*(math.exp(-l*nodeX[i])-math.exp(-l*nodeX[i+1]))/l**2
    if j==0: r+=math.exp(-2*l)/l**2
    return r
cden=[1,3,6]
Kc=sum(1.75*(1.75**j/cden[j])*Jc(j,1.75) for j in range(3)); print("Kc",Kc)
def parts(n):
    s=math.sqrt(n); k=math.ceil(s/1.75)
    lam=lambda m:(n-m)/(k*s)
    dc=lambda j:s**j/n
    Y=lambda j:[1/k,1/(3*k*k),1/(6*k**3)][j]
    Yc=lambda j:[1,1/(4*k),1/(12*k*k)][j]
    pair=n*(n-1)*sum(dc(j)*Jc(j,lam(2))*Y(j) for j in range(3))
    bd=2*n*sum(dc(j)*Jc(j,lam(1))*Yc(j) for j in range(3))
    # emp: k(1-1/k)^n -> log space
    emp=k*math.exp(n*math.log1p(-1/k))*((2.001+s)/s) if k>1 else 0
    return s,k,pair/s,bd/s,emp/s,(1+math.sqrt(2)+pair+bd+emp*s)/s
for n in [4,10,100,10**4,10**6,10**8,10**10]:
    print(n,parts(n))
