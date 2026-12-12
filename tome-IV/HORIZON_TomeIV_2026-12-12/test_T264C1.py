"""Independent exact checks for C1. No GRH or analytic estimate is tested."""
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache
from random import Random

@lru_cache(None)
def divs(n):
    return tuple(d for d in range(1,n+1) if n%d==0)
@lru_cache(None)
def mu(n):
    if n==1: return 1
    for p in range(2,isqrt(n)+1):
        if n%p==0: return 0 if n%(p*p)==0 else -mu(n//p)
    return -1
@lru_cache(None)
def red(d): return tuple(b for b in range(d) if gcd(b,d)==1)
@lru_cache(None)
def phi(d): return len(red(d))
@lru_cache(None)
def ram(d,n): return sum(e*mu(d//e) for e in divs(d) if n%e==0)
def prime(n): return n>=2 and all(n%p for p in range(2,isqrt(n)+1))
@lru_cache(None)
def population(N,semi):
    s=[]
    for r in range((N+2)//3,2*N//3+1):
        if not semi:
            if prime(r): s.append(r)
        elif any(r%p==0 and prime(p) and prime(r//p) and p**3>N and (r//p)**3>N for p in range(2,isqrt(r)+1)):
            s.append(r)
    return s

def check_rows(S,N,D):
    M=len(S); err=F(0); actual=F(0); main=F(0); rowchecks=0
    for d in range(1,D+1):
        assert all(r<=N and gcd(d,r)==1 for r in S)
        row=sum(ram(d,N-r) for r in S)
        counts={b:sum(r%d==b for r in S) for b in red(d)}
        assert row==sum(counts[b]*ram(d,N-b) for b in red(d))
        dev={b:F(counts[b])-F(M,phi(d)) for b in red(d)}
        mainrow=F(M*mu(d)*ram(d,N),phi(d))
        assert row-mainrow==sum(dev[b]*ram(d,N-b) for b in red(d))
        e=max(map(abs,dev.values()),default=F(0))
        rowbound=e*sum(abs(ram(d,N-b)) for b in red(d))
        assert abs(row-mainrow)<=rowbound
        err+=F(abs(mu(d)),phi(d))*rowbound
        actual+=F(mu(d)*row,phi(d))
        main+=F(mu(d)**2*ram(d,N)*M,phi(d)**2)
        rowchecks+=3
    assert abs(actual-main)<=err
    return rowchecks

counts={"reduced_row_identity":0,"all_class_l1_bound":0,"generic_row_discrepancy":0,"generic_main_bound":0,"channel_row_discrepancy":0,"channel_main_bound":0,"central_plateau":0,"prime_power_rectangle":0}
for d in range(1,81):
    for N in range(2*d+1):
        assert sum(ram(d,N-b) for b in red(d))==mu(d)*ram(d,N)
        counts['reduced_row_identity']+=1
        assert sum(abs(ram(d,N-b)) for b in range(d))<=d*len(divs(d))
        counts['all_class_l1_bound']+=1
rng=Random(26401)
for _ in range(500):
    N=rng.randrange(10,300); D=rng.randrange(1,14)
    S=[r for r in range(1,N+1) if all(gcd(r,d)==1 for d in range(1,D+1)) and rng.random()<.2]
    counts['generic_row_discrepancy']+=check_rows(S,N,D)
    counts['generic_main_bound']+=1
for N in range(32,401,2):
    D=isqrt(isqrt(N//2))
    for semi in (False,True):
        S=population(N,semi)
        counts['channel_row_discrepancy']+=check_rows(S,N,D)
        counts['channel_main_bound']+=1
        for X in (N//2,N):
            for r in S:
                assert X<=3*(N-r)<=4*X
                counts['central_plateau']+=1
for Y in range(1,1001):
    pp={p**k for p in range(2,isqrt(Y)+1) if prime(p) for k in range(2,Y.bit_length()) if p**k<=Y}
    assert len(pp)<=isqrt(Y)*(Y.bit_length()-1)
    counts['prime_power_rectangle']+=1
for k,v in counts.items(): print(k,v)
print('total',sum(counts.values()))
