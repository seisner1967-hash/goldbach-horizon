"""Exact finite checks. Not a substitute for Lean or an asymptotic proof."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
@lru_cache(None)
def divisors(n):
    ds=set()
    for d in range(1,isqrt(n)+1):
        if n%d==0: ds.update((d,n//d))
    return tuple(sorted(ds))
@lru_cache(None)
def mu(n):
    if n==1:return 1
    return -sum(mu(d) for d in divisors(n) if d<n)
@lru_cache(None)
def phi(n):
    return sum(gcd(a,n)==1 for a in range(n))
@lru_cache(None)
def ram(n,x):
    return sum(d*mu(n//d) for d in divisors(gcd(n,x)))
counts=dict(frequency_partition=0, euler=0, divisor_sum=0, independent_ramanujan_formula=0, complete_stride=0, reduced_tail=0, reduced_prefix=0)
for m in range(1,121):
    ds=divisors(m)
    b=sorted((m//d)*a for d in ds for a in range(d) if gcd(a,d)==1)
    assert b==list(range(m));counts['frequency_partition']+=1
    terms={d:Fraction(mu(d)**2,phi(d)) for d in ds}
    assert sum(terms.values())==Fraction(m,phi(m));counts['euler']+=1
    cuts=sorted({0,m,m+1,*ds,*(d-1 for d in ds)})
    for x in range(2*m+1):
        g=gcd(m,x)
        assert Fraction(ram(m,x))==Fraction(mu(m//g)*phi(m),phi(m//g));counts['independent_ramanujan_formula']+=1
        assert sum(ram(d,x) for d in ds)==(m if x%m==0 else 0);counts['divisor_sum']+=1
        model={d:Fraction(mu(d)*ram(d,x),phi(d)) for d in ds}
        assert sum(model.values())==(Fraction(m,phi(m)) if g==1 else 0);counts['complete_stride']+=1
        if g!=1:continue
        assert ram(m,x)==mu(m)
        for D in cuts:
            tail=sum((terms[d] for d in ds if d>D),Fraction())
            assert sum((model[d] for d in ds if d>D),Fraction())==tail
            assert sum((model[d] for d in ds if d<=D),Fraction())==Fraction(m,phi(m))-tail
            counts['reduced_tail']+=1
    for x in range(m):
        if gcd(x,m)!=1:continue
        for D in (0,m//2,m):
            J=3
            tail=sum((terms[d] for d in ds if d>D),Fraction())
            # Arbitrary integer input values: only the exact model is tested.
            vals=[(x+m*(j+1))%17 for j in range(J)]
            lhs=sum((Fraction(v)-sum((Fraction(mu(d)*ram(d,x+m*(j+1)),phi(d)) for d in ds if d<=D),Fraction()) for j,v in enumerate(vals)),Fraction())
            rhs=sum(vals)-Fraction(m*J,phi(m))+J*tail
            assert lhs==rhs;counts['reduced_prefix']+=1
for k,v in counts.items(): print(f'{k}: {v}')
print(f'Total: {sum(counts.values())} contrôles (groupes de tests réussis).')
