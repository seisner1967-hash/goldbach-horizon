"""Exact rational finite tests; not a Lean compilation or asymptotic proof."""
from math import gcd, isqrt
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from random import Random
@lru_cache(None)
def ds(n):
    return tuple(sorted({a for d in range(1,isqrt(n)+1) if n%d==0 for a in (d,n//d)}))
@lru_cache(None)
def mu(n):
    return 1 if n==1 else -sum(mu(d) for d in ds(n) if d<n)
@lru_cache(None)
def phi(n): return sum(gcd(n,a)==1 for a in range(n))
@lru_cache(None)
def ram(n,x): return sum(d*mu(n//d) for d in ds(gcd(n,x)))
counts=Counter();rng=Random(263)
for m in range(1,121):
    divs=ds(m); v=F(m,phi(m))
    u=[sum(F(mu(d)*ram(d,x),phi(d)) for d in divs) for x in range(m)]
    assert sum(z*z for z in u)==m*v;counts['complete_energy']+=1
    for x,z in enumerate(u):
        assert z==(v if gcd(m,x)==1 else 0);counts['complete_model']+=1
    for D in sorted({0,m,m+1,*divs,*(d-1 for d in divs)}):
        tail=lambda x:sum((F(mu(d)*ram(d,x),phi(d)) for d in divs if d>D), F(0))
        delta=sum((F(mu(d)**2,phi(d)) for d in divs if d>D), F(0))
        tv=[tail(x) for x in range(m)]
        assert sum(z*z for z in tv)==m*delta;counts['tail_period_energy']+=1
        for x in range(m):
            assert tail(x+3*m)==tv[x];counts['periodicity']+=1
            assert sum((F(mu(d)*ram(d,x),phi(d)) for d in divs if d<=D),F(0))+tv[x]==u[x];counts['decomposition']+=1
        for K in (0,1,2,5):
            assert sum(tv[x%m]**2 for x in range(K*m))==K*m*delta;counts['block_energy']+=1
        X=m+rng.randrange(m+1); S=[x for x in range(2*X+1) if rng.randrange(2)]
        assert sum(tv[x%m]**2 for x in S)<=3*X*delta;counts['start_energy_bound']+=1
        J=rng.randrange(5); lhs=F(0); P=F(0)
        for x in S:
            e=sum(F((x+m*(j+1))%23)-u[x%m] for j in range(J))
            t=sum(F((x+m*(j+1))%23)-sum((F(mu(d)*ram(d,x+m*(j+1)),phi(d)) for d in divs if d<=D),F(0)) for j in range(J))
            assert t==e+J*tv[x%m];counts['prefix_identity']+=1
            lhs+=t*t;P+=e*e
        assert lhs<=2*P+6*J*J*X*delta;counts['prefix_energy_bound']+=1
for k,v in counts.items():print(f'{k}: {v}')
print('Total:',sum(counts.values()))
