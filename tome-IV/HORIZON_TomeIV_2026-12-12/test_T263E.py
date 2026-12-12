"""Exact finite checks. Integer weights on primes replace logarithms for this
algebraic test only; this is not a numerical test of GRH or Prachar."""
from fractions import Fraction as Q
from math import gcd
from functools import lru_cache
import random

@lru_cache(None)
def divs(n): return tuple(d for d in range(1,n+1) if n%d==0)
@lru_cache(None)
def phi(n): return sum(gcd(k,n)==1 for k in range(n))
@lru_cache(None)
def mu(n):
    if n==1: return 1
    return -sum(mu(d) for d in divs(n) if d<n)
@lru_cache(None)
def ram(d,n): return sum(k*mu(d//k) for k in divs(gcd(d,n)))
@lru_cache(None)
def w(d,n): return Q(mu(d)*ram(d,n),phi(d))
@lru_cache(None)
def prime(n): return n>=2 and len(divs(n))==2
@lru_cache(None)
def lam(n):
    if n<2: return 0
    p=next(d for d in divs(n) if d>1)
    k=n
    while k%p==0: k//=p
    return p if k==1 else 0

def theta(n): return n if prime(n) else 0

def u(m,n): return Q(m,phi(m)) if gcd(m,n)==1 else Q(0)
def model(D,n): return sum((w(d,n) for d in range(1,D+1)),Q(0))

def sqsum(v): return sum(x*x for x in v)

counts=dict(cover=0, cover_energy=0, split=0, reduced_prefix=0, nonreduced_prefix=0, complete_energy=0, stride_energy=0, assembly=0, model_norm=0)
for X in range(1,201):
    ys={X//8,X//4,X//2,X}
    S=range(X//8,2*X+1)
    for x in S:
        assert any(y<=x<=2*y for y in ys)
        counts['cover']+=1
    assert sum(x*x for x in S)<=sum(sum(x*x for x in range(y,2*y+1)) for y in ys)
    counts['cover_energy']+=1
rng=random.Random(263)
for _ in range(250):
    X=rng.randint(8,65); m=rng.randint(1,X); J=rng.randint(1,X//m); D=rng.randint(1,12)
    S=sorted(rng.sample(range(1,2*X+1),rng.randint(1,2*X)))
    B=sqsum(lam(n)-theta(n) for n in range(3*X+1))
    delta=sum((Q(mu(d)**2,phi(d)) for d in divs(m) if d>D),Q(0))
    E=[]; U=[]; V=[]; F=[]; P=Q(0)
    for x in S:
        js=[x+m*j for j in range(1,J+1)]
        ep=sum(lam(n)-u(m,n) for n in js)
        up=sum(lam(n)-sum((w(d,n) for d in divs(m) if d<=D),Q(0)) for n in js)
        vp=sum(sum((w(d,n) for d in range(1,D+1) if m%d),Q(0)) for n in js)
        fp=sum(lam(n)-model(D,n) for n in js)
        assert fp==up-vp; counts['split']+=1
        if gcd(m,x)==1:
            assert ep==sum(lam(n) for n in js)-Q(m*J,phi(m)); P+=ep*ep; counts['reduced_prefix']+=1
        else:
            assert ep==sum(lam(n)-theta(n) for n in js); counts['nonreduced_prefix']+=1
        E.append(ep);U.append(up);V.append(vp);F.append(fp)
    assert sqsum(E)<=P+J*J*B; counts['complete_energy']+=1
    assert sqsum(U)<=2*(P+J*J*B)+6*J*J*X*delta; counts['stride_energy']+=1
    A=sum(Q(d*mu(d)**2,phi(d)**2) for d in range(1,D+1))
    assert sqsum(F)<=4*(P+J*J*B)+12*J*J*X*delta+2*(2*X+1+D**4)*J*A
    counts['assembly']+=1
    coeff=sum(Q(mu(d)**2,phi(d)) for d in range(1,D+1))
    assert sqsum(model(D,x) for x in S)<=(2*X+1+D**4)*coeff
    counts['model_norm']+=1
for k,v in counts.items(): print(f'{k}: {v}')
print('Total:',sum(counts.values()))
