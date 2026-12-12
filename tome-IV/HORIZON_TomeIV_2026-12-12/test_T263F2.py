"""Finite regression checks, not a Lean or Prachar certificate."""
from math import isqrt, pi
from cmath import exp
from random import Random
from collections import Counter
rng=Random(26302)
counts=Counter()
def base(r,R,b): return b[0]+r*b[1]*R
def nblock(r,R,T,b):
    v=base(r,R,b)
    return min(R,(T-1-v)//r+1) if v<T else 0
def rect(r,R,T): return [(a,b) for a in range(r) for b in range(T//(r*R)+1)]
def shift(q,r,b,x): return x+q*b-q*r
for T in range(81):
    for R in range(1,11):
        for r in range(1,R+1):
            B=rect(r,R,T)
            assert len(B)*R<=T+r*R
            counts['cardinal_rectangles']+=1
            seen=[]
            for b in B:
                n=nblock(r,R,T,b)
                assert 0<=n<=R
                for j in range(R):
                    t=base(r,R,b)+r*j
                    assert (j<n)==(t<T)
                    counts['fibres_exactes']+=1
                    if j<n:
                        assert (t%r,t//r//R)==b and t//r%R==j
                        seen.append(t)
                        counts['inversions_exactes']+=1
            assert sorted(seen)==list(range(T))
            assert sum((t+1)**3-7*t for t in seen)==sum((t+1)**3-7*t for t in range(T))
            counts['partitions_et_sommes']+=1
for _ in range(3000):
    T=rng.randint(1,120); R=rng.randint(1,isqrt(T)); r=rng.randint(1,R)
    q=rng.randint(1,30); X=100*q*T+rng.randint(0,500); Y=X+X//2
    N=rng.randint(1,T); eps=rng.randint(0,1); B=rect(r,R,N)
    b=rng.choice([b for b in B if nblock(r,R,N,b)>0]); v=base(r,R,b)+eps
    j=rng.randint(1,nblock(r,R,N,b)); x=rng.choice([X//5,2*X,rng.randint(X//5,2*X)])
    y=shift(q,r,v,x)
    assert x>=q*r and Y//8<=y<=2*Y and 3*q*r*j<=Y//8
    counts['couvertures_et_pas']+=1
    assert shift(q,r,v,x+1)==y+1
    for i in range(j):
        assert x+q*(v+r*i)==y+q*r*(i+1)
        counts['translations_exactes']+=1
# Exhaustive small-floor boundary check, including qT=0.
for X in range(2001):
    for p in range(X//100+1):
        Y=X+X//2
        assert X//5-p>=Y//8 and 2*X+p<=2*Y and 3*p<=Y//8
        counts['bornes_entieres_arrondies']+=1
# Numerical checks with synthetic complex sequences; NOT certified interval arithmetic.
for _ in range(400):
    T=rng.randint(1,70); R=isqrt(T); q=rng.randint(1,5); N=rng.randint(0,T); eps=rng.randint(0,1)
    alpha=rng.uniform(-3,3)
    r=min(range(1,R+1),key=lambda k:abs(k*alpha-round(k*alpha)))
    c=round(r*alpha); gamma=r*alpha-c
    assert abs(gamma)<=1/(R+1)+1e-12
    B=rect(r,R,N); S=range(4)
    f=[complex(rng.randint(-4,4),rng.randint(-4,4)) for _ in range(q*(T+R+3)+8)]
    U=max([0]+[sum(abs(sum(f[x+q*(base(r,R,b)+eps+r*i)] for i in range(j)))**2 for x in S) for b in B for j in range(nblock(r,R,N,b)+1)])
    direct=[sum(f[x+q*(t+eps)]*exp(2j*pi*t*alpha) for t in range(N)) for x in S]
    regroup=[sum(f[x+q*(base(r,R,b)+eps+r*j)]*exp(2j*pi*(base(r,R,b)*alpha+j*gamma)) for b in B for j in range(nblock(r,R,N,b))) for x in S]
    assert max(abs(a-b) for a,b in zip(direct,regroup))<1e-7
    assert R**2*sum(abs(v)**2 for v in direct)<=(N+r*R)**2*2*(1+(2*pi)**2)*U+1e-7
    counts['energie_tordue_flottants']+=1
    # Test start-dependent smooth weight, using the actual uniform twisted prefix energy.
    z=lambda x,t:f[x+q*(t+eps)]*exp(2j*pi*t*alpha)
    U2=max(sum(abs(sum(z(x,t) for t in range(n)))**2 for x in S) for n in range(T+1))
    w=lambda x,t: complex(1-(x+1)*t/(4*T))
    v=sum(abs(sum(z(x,t)*w(x,t) for t in range(T)))**2 for x in S)
    assert v<=4*U2+1e-7
    counts['lissage_flottants']+=1
for k,v in counts.items(): print(k,v)
print('total',sum(counts.values()))
