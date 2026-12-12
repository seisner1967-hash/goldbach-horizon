"""Exact finite regression tests; not tests of GRH or the smooth Fourier estimates."""
from fractions import Fraction as F
from math import gcd, isqrt
from random import Random
from collections import Counter
from functools import lru_cache
rng=Random(26402)
c=Counter()
@lru_cache(None)
def divs(n): return tuple(d for d in range(1,n+1) if n%d==0)
@lru_cache(None)
def mu(n):
    if n==1:return 1
    return -sum(mu(d) for d in divs(n) if d<n)
@lru_cache(None)
def phi(n):return sum(gcd(a,n)==1 for a in range(n))
@lru_cache(None)
def ram(d,x):return sum(e*mu(d//e) for e in divs(d) if x%e==0)
for d in range(1,41):
    for _ in range(100):
        l=rng.randrange(200);u=l+rng.randrange(100);b=rng.randrange(d)
        C=[n for n in range(l,u+1) if n%d==b]
        assert len(C)<=u//d+1-l//d
        assert len(C)<=F(u-l,d)+2
        c['interval_class']+=1
for _ in range(1500):
    d=rng.randrange(1,20); b=rng.randrange(d)
    S=set(range(rng.randrange(1,100)))
    B={n for n in S if rng.randrange(3)==0}
    v={n:F(rng.randrange(11),10) for n in S}
    w={n:(F(rng.randrange(11),10) if n in B else v[n]) for n in S}
    vc=sum(v[n] for n in S if n%d==b); wc=sum(w[n] for n in S if n%d==b)
    assert abs(vc-wc)<=sum(n%d==b for n in B)
    c['weighted_boundary']+=1
    bs=[a for a in range(d) if gcd(a,d)==1]
    V=[sum(v[n] for n in S if n%d==a) for a in bs]
    W=[sum(w[n] for n in S if n%d==a) for a in bs]
    mV=sum(V)/F(len(bs));mW=sum(W)/F(len(bs)); bd=max(abs(vv-ww) for vv,ww in zip(V,W))
    for vv,ww in zip(V,W):
        assert abs(vv-mV)<=abs(ww-mW)+2*bd
        c['centered_perturbation']+=1
for d in range(1,101):
    for n in range(2*d):
        assert sum(abs(ram(d,n-b)) for b in range(d))<=d*len(divs(d))
        c['ramanujan_row']+=1
for D in range(1,201):
    H=sum((F(1,d) for d in range(1,D+1)),F(0))
    assert sum(len(divs(d)) for d in range(1,D+1))<=D*H
    assert sum(F(len(divs(d)),d) for d in range(1,D+1))<=H**2
    c['divisor_sum']+=1
for _ in range(250):
    D=rng.randrange(1,13);N=rng.randrange(30,180)
    S=[r for r in range(1,N+1) if all(gcd(r,d)==1 for d in range(1,D+1)) and rng.randrange(2)]
    V=F(rng.randrange(30),3)
    err={d:max(abs(F(sum(r%d==b for r in S))-F(len(S),phi(d))) for b in range(d) if gcd(b,d)==1) for d in range(1,D+1)}
    U=max([F(0)]+[err[d]-V/d for d in err])
    w={d:F(abs(mu(d)),phi(d))*sum(abs(ram(d,N-b)) for b in range(d) if gcd(b,d)==1) for d in err}
    main=sum(F(mu(d),phi(d))*sum(ram(d,N-r) for r in S)-len(S)*F(mu(d)**2,phi(d)**2)*ram(d,N) for d in err)
    assert abs(main)<=U*sum(w.values())+V*sum(w[d]/d for d in err)
    c['two_budget']+=1
prime=lambda n:n>=2 and all(n%i for i in range(2,isqrt(n)+1))
P=[p for p in range(2,1001) if prime(p)]
for N in range(27,601):
    pairs=[(p,q) for p in P if p*p<=2*N//3 and p**3>N for q in P if q>=p and 3*p*q>=N and 3*p*q<=2*N]
    S={p*q for p,q in pairs}
    assert len(S)==len(pairs)
    for d in range(1,max(2,isqrt(isqrt(N))+1)):
        assert all(gcd(r,d)==1 for r in S)
        for b in range(d):
            if gcd(b,d)!=1:continue
            assert sum(r%d==b for r in S)==sum(q%d==(b*pow(p,-1,d))%d for p,q in pairs)
            c['semiprime_class']+=1
for k,v in c.items(): print(k,v)
print('total',sum(c.values()))
