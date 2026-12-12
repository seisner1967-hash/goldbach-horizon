from fractions import Fraction as F
from collections import defaultdict, Counter
from random import Random
from math import isqrt, pi
from cmath import exp
rng=Random(263061)
c=Counter()
# Exact rational Abel identity and energy estimates, including n=0.
for _ in range(1000):
    n=rng.randrange(0,24); R=max(1,n)+rng.randrange(0,5)
    z=[[F(rng.randrange(-15,16),rng.randrange(1,9)) for j in range(n)] for x in range(5)]
    w=[F(rng.randrange(-R,R+1),R) for j in range(n+1)]
    pref=[[sum(row[:j]) for j in range(n+1)] for row in z]
    vals=[sum(a*b for a,b in zip(row,w)) for row in z]
    for i in range(5):
        assert vals[i] == pref[i][n]*w[n]+sum(pref[i][j+1]*(w[j]-w[j+1]) for j in range(n)); c['Abel exact']+=1
    U=max(sum(p[j]**2 for p in pref) for j in range(n+1))
    delta=max((abs(w[j]-w[j+1]) for j in range(n)),default=F(0))
    assert sum(v*v for v in vals)<=2*(1+n*n*delta*delta)*U; c['Energy exact']+=1
# Geometry of all allowed denominators and block lengths, finite exact checks.
for T in range(1,151):
    R=isqrt(T)
    for r in range(1,R+1):
        blocks=defaultdict(list)
        for t in range(T):
            a,b=t%r,t//r//R; j=t//r%R
            assert t==a+r*(b*R+j); c['Index reconstruction exact']+=1
            blocks[a,b].append((j,t))
        assert len(blocks)*R<=T+r*R; c['Block count exact']+=1
        for (a,b),vs in blocks.items():
            assert [j for j,t in vs]==list(range(len(vs))) and len(vs)<=R; c['Block fibers exact']+=1
# Dirichlet rational inputs, complex phases and quadratic estimates.
for _ in range(500):
    T=rng.randrange(1,121); R=isqrt(T); alpha=F(rng.randrange(-400,401),rng.randrange(1,400))
    r=next(r for r in range(1,R+1) if abs(r*alpha-round(r*alpha))<=F(1,R+1)); gamma=r*alpha-round(r*alpha)
    c['Dirichlet rational exact']+=1
    blocks=defaultdict(list)
    for t in range(T): blocks[t%r,t//r//R].append(t)
    f=[[complex(rng.randrange(-10,11),rng.randrange(-10,11)) for _ in range(T)] for _ in range(4)]
    U=max(sum(abs(sum(row[t] for t in ts[:j]))**2 for row in f) for ts in blocks.values() for j in range(len(ts)+1))
    e=lambda x: exp(2j*pi*float(x%1))
    total=[sum(row[t]*e((t+1)*alpha) for t in range(T)) for row in f]
    split=[sum(sum(row[t]*e((ts[0]+1)*alpha+j*gamma) for j,t in enumerate(ts)) for ts in blocks.values()) for row in f]
    assert all(abs(a-b)<1e-8 for a,b in zip(total,split)); c['Phase recomposition floating']+=1
    assert sum(abs(v)**2 for v in total)<=len(blocks)**2*2*(1+(2*pi)**2)*U+1e-7; c['Twisted energy floating']+=1
# Verify the two-scale coverage including the negative first-block shift.
for _ in range(3000):
    X=rng.randrange(100,100000); T=rng.randrange(1,X//100+1); q=rng.randrange(1,X//(100*T)+1)
    R=isqrt(T); r=rng.randrange(1,R+1); x=rng.randrange((X+4)//5,2*X+1); t0=rng.randrange(1,T+1)
    y=x+q*(t0-r); Y=X if x<=X else 2*X
    assert Y//8<=y<=2*Y and 3*q*r*R<=Y//8; c['Translated start coverage exact']+=1
for k,v in c.items(): print(f'{k}: {v}')
print('total',sum(c.values()))
