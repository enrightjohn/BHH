import numpy as np, math
nodeX=np.array([0,.25,.5,1,2.])
qTab=np.array([[1e-3,1,0],[.251,.543,.241],[.501,.289,.333],[1.001,.091,.325],[2.001,.017,.220]])
slope=np.array([[(qTab[i+1,j]-qTab[i,j])/(nodeX[i+1]-nodeX[i]) for i in range(4)] for j in range(3)])
ramp=lambda a,x: np.maximum(x-a,0)
def Afun(j,x):
    r=qTab[0,j]+0*x
    for i in range(4): r=r+slope[j,i]*(ramp(nodeX[i],x)-ramp(nodeX[i+1],x))
    return r+(ramp(2,x) if j==0 else 0)
def Jc(j,l):
    r=qTab[0,j]/l
    for i in range(4): r+=slope[j,i]*(math.exp(-l*nodeX[i])-math.exp(-l*nodeX[i+1]))/l**2
    if j==0: r+=math.exp(-2*l)/l**2
    return r
def integ(f,a,b,N=4000001):
    x=np.linspace(a,b,N); y=f(x); return np.trapezoid(y,x)
for l in [0.3,1.0,1.75,2.5,40.0]:
    for j in range(3):
        L=60/l
        q=integ(lambda x:Afun(j,x)*np.exp(-l*x),0,L)
        print("Jc",j,l,q,Jc(j,l),abs(q-Jc(j,l)))
for a in [0,.5,3]:
    l=1.3; print("ramp",integ(lambda x:ramp(a,x)*np.exp(-l*x),0,60),math.exp(-l*a)/l**2)
# weighted comparison
for (n,k) in [(4,1),(10,2),(100,6),(10000,58),(25,3)]:
  s=math.sqrt(n)
  for j in range(3):
    c=s**j/s
    for m in (n-2,n-1):
        A=lambda x:Afun(j,x)
        lhs_pair=integ(lambda t:(1-t)*(c*A(s*t)*(1-t/k)**m),0,1,200001)
        lhs_sing=integ(lambda t:c*A(s*t)*(1-t/k)**m,0,1,200001)
        lam=m/(k*s)
        rhs=c/s*Jc(j,lam)
        assert lhs_pair<=lhs_sing+1e-12 and lhs_sing<=rhs+1e-12,(n,k,j,m,lhs_pair,lhs_sing,rhs)
        print(n,k,j,m,lhs_pair,lhs_sing,rhs)
