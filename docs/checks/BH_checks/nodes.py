from fractions import Fraction as F
import itertools
tab={0:(F(1,1000),F(1),F(0)),1:(F(251,1000),F(543,1000),F(241,1000)),2:(F(501,1000),F(289,1000),F(333,1000)),3:(F(1001,1000),F(91,1000),F(325,1000)),4:(F(2001,1000),F(17,1000),F(220,1000))}
xs=[F(0),F(1,4),F(1,2),F(1),F(2)]
# poly P(y)=Q^2 - x^2 - y^2, coefficient list low->high
def P(i):
    q0,q1,q2=tab[i];x=xs[i]
    c=[q0*q0-x*x, 2*q0*q1, q1*q1+2*q0*q2-1, 2*q1*q2, q2*q2]
    return c
def ev(c,y): return sum(a*y**k for k,a in enumerate(c))
def der(c): return [k*c[k] for k in range(1,len(c))]
# Sturm sequence count of roots in [0,7/4] (exact)
def pdiv(a,b):
    a=a[:]
    while len(a)>=len(b) and any(a):
        f=a[-1]/b[-1]; s=len(a)-len(b)
        for k in range(len(b)): a[s+k]-=f*b[k]
        a.pop()
    while a and a[-1]==0: a.pop()
    return a
def sturm(c):
    c=c[:]
    while c and c[-1]==0: c.pop()
    seq=[c,der(c)]
    while True:
        r=pdiv(seq[-2],seq[-1])
        if not r: break
        seq.append([-t for t in r])
        if len(r)==1: break
    return seq
def var(seq,y):
    v=[ev(s,y) for s in seq if s]; v=[t for t in v if t!=0]
    return sum(1 for a,b in zip(v,v[1:]) if a*b<0)
for i in range(5):
    c=P(i); s=sturm(c)
    lo,hi=F(0),F(7,4)
    nroots=var(s,lo)-var(s,hi)
    # min over interval: critical pts via bisection of derivative sign changes (float) then exact eval
    import numpy as np
    ys=[F(k,100000)*F(7,4) for k in range(100001)]
    vals=[ev(c,y) for y in ys[::50]]
    m=min(vals)
    print(i,"P(0)=",float(ev(c,F(0))),"P(7/4)=",float(ev(c,F(7,4))),"sturm roots in [0,7/4] (incl mult, excl endpoint 0 if root):",nroots,"min grid",float(m))
    # exact min using derivative roots: real roots of cubic by float then rational refine
    d=der(c); roots=np.roots([float(t) for t in d[::-1]])
    cand=[y for y in roots if abs(y.imag)<1e-12 and 0<=y.real<=1.75]
    for r in cand:
        print("   crit",r.real,"P=",float(ev(c,F(r.real).limit_denominator(10**12))))
