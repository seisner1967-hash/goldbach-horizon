"""Independent exact arithmetic check, using integer Ramanujan sums."""
from fractions import Fraction
from math import gcd
from functools import lru_cache

@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1,n+1) if n%d==0)

@lru_cache(None)
def mu(n):
    if n == 1: return 1
    return -sum(mu(d) for d in divisors(n) if d<n)

@lru_cache(None)
def phi(n):
    return sum(gcd(a,n)==1 for a in range(n))

@lru_cache(None)
def ram(d,k):
    return sum(e*mu(d//e) for e in divisors(gcd(d,k)))

count=0
for m in range(1,151):
    ds=divisors(m)
    for D in sorted({0,m,m+1,*ds,*(d-1 for d in ds)}):
        omitted=[d for d in ds if d>D]
        freq=[(m//d)*a for d in omitted for a in range(d) if gcd(a,d)==1]
        assert len(freq)==len(set(freq)) and all(0<=b<m for b in freq)
        lhs=sum((sum((Fraction(mu(d)*ram(d,k),phi(d)) for d in omitted),Fraction())**2 for k in range(m)),Fraction())/m
        rhs=sum((Fraction(mu(d)**2,phi(d)) for d in omitted),Fraction())
        assert lhs==rhs,(m,D,lhs,rhs)
        count+=1
print(f'{count} cas exacts réussis (m=1..150, seuils aux frontières des diviseurs).')
