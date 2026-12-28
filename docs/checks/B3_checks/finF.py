import numpy as np
from math import sqrt,exp,ceil
import sys; sys.path.insert(0,'/tmp/b3')
from fin import exactEP
from numpy.polynomial.legendre import leggauss
Xg,Wg=leggauss(12)
def integ(f,a,b): return ((b-a)/2*Wg*f((Xg+1)/2*(b-a)+a)).sum()
xn=[0,.25,.5,1,2]
Q=[(0.001,1.000,0.000),(0.251,0.543,0.241),(0.501,0.289,0.333),(1.001,0.091,0.325),(2.001,0.017,0.220)]
def hat(i,x):
    x=np.asarray(x,float); out=np.zeros_like(x); n=len(xn)
    if i>0:
        a,b=xn[i-1],xn[i]; out=np.where((x>=a)&(x<=b),(x-a)/(b-a),out)
        if i==n-1: out=np.where(x>b,1.0,out)
    if i<n-1:
        a,b=xn[i],xn[i+1]; out=np.where((x>=a)&(x<=b),(b-x)/(b-a),out)
    return out
def Jx(i,lam):
    """int_0^inf lam' ... returns int_0^inf e^{-lam x} hat_i(x) dx"""
    tot=0
    for a,b in zip(xn[:-1],xn[1:]): tot+=integ(lambda x:np.exp(-lam*x)*hat(i,x),a,b)
    if i==len(xn)-1: tot+=exp(-lam*xn[-1])/lam
    return tot
def bound(n):
    k=int(ceil(sqrt(n/3.0))); w=1.0/k; cn=sqrt(n)*w
    # x=sqrt(n) t ; t = x/sqrt n ; density of pair gap: n(n-1) w (1-t)(1-wt)^{n-2} dt <= n(n-1) w e^{-(n-2) w t} dt ; (n-2) w t=(n-2) w x/sqrt n = rho cn... 
    lam=(n-2)*w/sqrt(n); lam1=(n-1)*w/sqrt(n)
    pair=0; se=0
    for i,(q0,q1,q2) in enumerate(Q):
        mp=q0+q1*cn/3+q2*cn**2/6
        mc=q0+q1*cn/4+q2*cn**2/12
        pair+=n*(n-1)*w/sqrt(n)*Jx(i,lam)*mp
        se+=2*n/sqrt(n)*Jx(i,lam1)*mc
    # G-tail (x - 2)+ : int_2^inf (x-2) e^{-lam x}
    tp=n*(n-1)*w/sqrt(n)*exp(-lam*2)/lam**2; ts=2*n/sqrt(n)*exp(-lam1*2)/lam1**2
    emp=k*(1-w)**n*(Q[-1][0]+sqrt(n))   # f(1,0)=hat_N*q0 + (sqrt n -2)+
    # total in units: sum d <= (1/sqrt n)*[...]: pair etc computed as (1/sqrt n)*[Sum] ; 
    return (pair+se+tp+ts)/sqrt(n)*sqrt(n)*0+ (pair+se+tp+ts)/1.0*(1/sqrt(n))*sqrt(n)/sqrt(n)*sqrt(n)/sqrt(n)*0 + 0
# simpler explicit recomputation:
def bound2(n):
    k=int(ceil(sqrt(n/3.0))); w=1.0/k; cn=sqrt(n)*w
    lam=(n-2)*w/sqrt(n); lam1=(n-1)*w/sqrt(n)
    # d = (1/sqrt n) * sqrt(x^2+y'^2); sum_P d <= (1/sqrt n) sum_edges F(x,y'); E sum_RR F = n(n-1) w * int (1-t)... dt ; dt = dx/sqrt n
    pair=0; se=0
    for i,(q0,q1,q2) in enumerate(Q):
        mp=q0+q1*cn/3+q2*cn**2/6; mc=q0+q1*cn/4+q2*cn**2/12
        pair+=n*(n-1)*w/sqrt(n)*Jx(i,lam)*mp
        se+=2*n*w/sqrt(n)*Jx(i,lam1)*mc*0  # placeholder replaced below
    # start/end: n * int_0^1 a(t)(1-wt)^{n-1} dt * Ycen ; dt=dx/sqrt n
    se=0
    for i,(q0,q1,q2) in enumerate(Q):
        mc=q0+q1*cn/4+q2*cn**2/12
        se+=2*n/sqrt(n)*Jx(i,lam1)*mc
    tp=n*(n-1)*w/sqrt(n)*exp(-lam*2)/lam**2; ts=2*n/sqrt(n)*exp(-lam1*2)/lam1**2
    emp=k*(1-w)**n*(Q[-1][0]+sqrt(n))
    return (pair+se+tp+ts+emp)/n
for n in [2000,10000,100000,10**6,10**8,10**10,10**12]:
    k=int(ceil(sqrt(n/3.0)))
    ex=sum(exactEP(n,k))/sqrt(n) if n<=100000 else float('nan')
    print(f"n={n:>14d}  boundF/sqrt n={bound2(n):.5f}   exact E sum_P d/sqrt n={ex:.5f}")
