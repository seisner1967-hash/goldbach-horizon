"""Independent finite regression tests; complex tests are floating point."""
from collections import Counter
from math import pi
from cmath import exp
from random import Random
from fractions import Fraction
rng=Random(26303)
counts=Counter()
def wave(d,a,k):
    return exp(2j*pi*((k*a)/d)) if d else 1+0j

def close(a,b):
    assert abs(a-b) <= 1e-8*(1+abs(a)+abs(b)), (a,b)

def le(a,b):
    assert a <= b + 1e-8*(1+abs(a)+abs(b)), (a,b)

for X in range(200,2401,13):
    for q in range(1,8):
        for H in range(1,X//(200*q)+1):
            for x in range(X//5):
                # Maximal i suffices for all 0 <= i < 2H.
                assert 4*(x+q*(2*H-1)) < X
                counts['support exact']+=1

for d in range(1,33):
    for i in range(d):
        for v in range(d):
            close(exp(2j*pi*i*(v/d)),wave(d,i,v)); counts['phases float']+=1

# Small synthetic reflection instances with full, then restricted, spectral sum.
for _ in range(75):
    H=rng.randint(1,5); q=rng.randint(1,3); a=rng.randint(q*H+1,30)
    K=rng.sample(range(1,a-q*H+1),rng.randint(1,a-q*H))
    f=[complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(a+2*q*H+1)]
    h={r:complex(rng.randint(-2,2),rng.randint(-2,2)) for r in K}
    W=max(sum(abs(sum(f[x+q*i]*wave(4*H,i,v) for i in range(2*H)))**2 for x in range(a+1)) for v in range(4*H))
    vals=[abs(sum(f[a+q*k-r]*h[r] for r in K))**2 for k in range(H)]
    le(H**2*sum(vals),W*H*sum(abs(z)**2 for z in h.values())); counts['reflection float']+=1
    threshold=rng.randint(1,5)
    B=sum(v>=threshold**2 for v in vals)
    le(B*threshold**2,sum(vals)); counts['threshold float']+=1

for _ in range(24):
    q=1; H=rng.randint(1,3); X=200*q*H; a=X//2
    f=[0j if 4*n<X else complex(rng.randint(-3,3),rng.randint(-3,3)) for n in range(a+2*q*H+1)]
    for v in range(4*H):
        z=[abs(sum(f[x+q*i]*wave(4*H,i,v) for i in range(2*H)))**2 for x in range(a+1)]
        close(sum(z),sum(z[X//5:])); counts['restricted spectrum float']+=1

for _ in range(3000):
    n=rng.randint(1,60); K=rng.sample(range(1,n+1),rng.randint(0,n))
    f={r:rng.randint(-10,10) for r in K}
    h1={r:rng.randrange(2) for r in K}; h2={r:rng.randrange(2) for r in K}
    u=sum(f[r]*h1[r] for r in K); v=sum(f[r]*h2[r] for r in K)
    E=sum(z*z for z in f.values()); M=sum(h1[r]!=h2[r] for r in K)
    assert (u-v)**2 <= E*M
    counts['freeze exact']+=1
    lam=Fraction(rng.randint(0,30),2)
    if abs(u)>=lam and (u-v)**2<=(lam/2)**2:
        assert abs(v)>=lam/2; counts['frozen threshold exact']+=1
for k,v in counts.items(): print(f'{k}: {v}')
print('total',sum(counts.values()))
