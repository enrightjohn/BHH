import numpy as np
from numpy.polynomial.laguerre import laggauss
from numpy.polynomial.legendre import leggauss
# limiting integral f(c)=E sqrt(G^2/c^2+c^2 T^2), G~Exp(1), T tri density 2(1-t) on [0,1]
gl,wl=laggauss(120)
tl,tw=leggauss(200); tl=(tl+1)/2; tw=tw/2
dens=2*(1-tl)
def f(c):
    G=gl[:,None]; T=tl[None,:]
    v=np.sqrt(G**2/c**2+c**2*T**2)
    return (wl[:,None]*(tw*dens)[None,:]*v).sum()
def f_jensenG(c): # Jensen over G only, exact over T
    return (tw*dens*np.sqrt(2/c**2+c**2*tl**2)).sum()
def f_jensenT(c): # Jensen over T only, exact over G
    return (wl*np.sqrt(gl**2/c**2+c**2/6)).sum()
def f_jensen(c): return np.sqrt(2/c**2+c**2/6)
def f_L1(c): return 1/c+c/3
cs=np.linspace(1.2,2.6,1401)
for name,fn in [('exact',f),('JensenG,exactT',f_jensenG),('JensenT,exactG',f_jensenT),('Jensen both',f_jensen),('L1',f_L1)]:
    v=np.array([fn(c) for c in cs]); i=v.argmin()
    print(f"{name:18s} min {v[i]:.5f} at c={cs[i]:.4f} c^2={cs[i]**2:.4f}")
