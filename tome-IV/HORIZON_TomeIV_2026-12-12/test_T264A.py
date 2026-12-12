"""Exact combinatorial regression + floating-point log/norm checks.
No Lean compilation or verification of GRH is performed by this script."""
from math import log, sqrt, exp, gcd, isqrt
from fractions import Fraction
from collections import Counter
from random import Random

lim=1000
primes=[n for n in range(2,lim+1) if all(n%d for d in range(2,isqrt(n)+1))]
P=set(primes)
# Indicator of prime powers, and exact number of prime factors with multiplicity.
pp=[0]*(lim+1); vm=[0.]*(lim+1)
for p in primes:
    n=p
    while n<=lim:
        pp[n]=1; vm[n]=log(p); n*=p
prefix=[0.]
for v in vm: prefix.append(prefix[-1]+v)
omega=[0]*(lim+1)
for d in range(1,lim+1):
    if pp[d]:
        for n in range(d,lim+1,d): omega[n]+=1
cnt=Counter(); C=log(4)+4
for Y in range(1,501):
    pairs={(p,q) for p in range(1,Y+1) for q in range(1,Y//p+1)}
    divpairs={(n,d) for n in range(1,Y+1) for d in range(1,n+1) if n%d==0}
    assert {(p*q,p) for p,q in pairs}==divpairs and len(pairs)==len(divpairs)
    cnt['factor_pair_bijection_exact']+=1
    assert sum(pp[p] for p,q in pairs)==sum(omega[1:Y+1])
    cnt['weighted_reindex_integer_exact']+=1
    a=sum(vm[p] for p,q in pairs)
    assert abs(a-sum(log(n) for n in range(1,Y+1)))<1e-8*Y
    cnt['von_mangoldt_divisor_identity_float']+=1
    assert sum(vm[p]*vm[q] for p,q in pairs)<=C*Y*log(Y)+1e-9
    cnt['factor_pair_weight_float']+=1
    assert sum(v*v for v in vm[:Y])<=C*Y*log(Y)+1e-9
    cnt['mangoldt_energy_float']+=1
    # Exact distinct central products, including squares.
    rough=[(p,q) for p in primes if p**3>Y for q in primes if p<=q and q**3>Y and (Y+2)//3<=p*q<=2*Y//3]
    pop={p*q for p,q in rough}
    assert len(rough)==len(pop)
    cnt['rough_products_unique_exact']+=1
    assert all((p,q) in pairs for p,q in rough)
    cnt['rough_products_pair_subset_exact']+=1
    assert len(pop)*(log(Y)/3)**2 <= C*Y*log(Y)+1e-9
    cnt['semi_mass_float']+=1
    if Y>1:
        m=sum((Y+2)//3<=p<=2*Y//3 for p in primes)
        assert m<=log(4)*Y/log(sqrt(Y))+sqrt(Y)+1e-9
        cnt['prime_mass_float']+=1

def mu(n):
    s=1
    for p in primes:
        if p*p>n: break
        if n%p==0:
            n//=p; s=-s
            if n%p==0:return 0
    return -s if n>1 else s

def phi(n): return sum(gcd(n,a)==1 for a in range(n))
def ram(d,n): return sum(k*mu(d//k) for k in range(1,d+1) if d%k==0 and n%k==0)
rng=Random(264)
for _ in range(150):
    M=rng.randrange(2,160); D=rng.randrange(1,13)
    F=[sum((Fraction(mu(d)*ram(d,n),phi(d)) for d in range(1,D+1)),Fraction(0)) for n in range(M)]
    v=[vm[n]-float(F[n]) for n in range(M)]
    budget=2*C*M*log(M)+2*(M+D**4)*exp(6)*(1+log(D))
    assert sum(x*x for x in v)<=budget+1e-8
    cnt['global_norm_float']+=1
    n=rng.randrange(M); K=rng.sample(range(n+1),rng.randrange(n+2))
    assert len({n-r for r in K})==len(K)
    cnt['reflected_indices_exact']+=1
    assert sum((v[n-r]*rng.random())**2 for r in K)<=budget+1e-8
    cnt['reflected_norm_float']+=1
for k,v in cnt.items(): print(k,v)
print('exact',sum(v for k,v in cnt.items() if k.endswith('_exact')))
print('float',sum(v for k,v in cnt.items() if k.endswith('_float')))
print('total',sum(cnt.values()))
