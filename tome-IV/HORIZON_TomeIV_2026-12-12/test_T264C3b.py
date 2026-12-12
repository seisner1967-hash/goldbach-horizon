"""Exact rational regression checks for T264-C3b (not a Lean proof)."""
from fractions import Fraction as F
from math import gcd, isqrt
from random import Random
from collections import Counter
rng=Random(26403)
counts=Counter()
def check(group, cond):
    assert cond, group
    counts[group]+=1
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
primes=[p for p in range(2,151) if prime(p)]
def prod(xs):
    out=F(1)
    for x in xs: out*=x
    return out
def local(n,p): return F(1,p-1) if n%p==0 else -F(1,(p-1)**2)
def twin(p): return 1-F(1,(p-1)**2) if p>2 else F(1)
def correction(n,p): return F(p-1,p-2) if p>2 and n%p==0 else F(1)
for n in range(2,202,2):
    for p in range(151):
        lhs=1+local(n,p) if prime(p) else F(1)
        rhs=(2 if p==2 else 1)*(twin(p) if prime(p) else 1)*(correction(n,p) if prime(p) else 1)
        check("pointwise_factor",lhs==rhs)
for n in range(2,102,2):
    for k in range(3,151):
        ps=[p for p in primes if p<k]
        lhs=prod(1+local(n,p) for p in ps)
        rhs=2*prod(twin(p) for p in ps)*prod(correction(n,p) for p in ps)
        check("prefix_factorization", lhs==rhs)
        if k>n:
            check("correction_stability",prod(correction(n,p) for p in ps)==prod(correction(n,p) for p in primes))
# exact Rankin test over finite supports; squared inequality avoids irrational square roots.
for n in range(2,62,2):
    for pcut in [3,5,7,11,13,17,19]:
        terms={1:F(1)}
        for p in primes:
            if p>pcut: break
            terms.update({d*p:v*local(n,p) for d,v in list(terms.items())})
        total=sum(terms.values())
        check("support_expansion",total==prod(1+local(n,p) for p in primes if p<=pcut))
        for dcut in range(1,pcut+1):
            truncated=sum(v for d,v in terms.items() if d<=dcut)
            tail=sum(abs(v) for d,v in terms.items() if d>dcut)
            # upper bound sqrt(d) by ceil sqrt(d), all exact
            weighted=sum(abs(v)*(isqrt(d)+(isqrt(d)**2<d)) for d,v in terms.items())
            check("rankin_triangle",abs(total-truncated)<=tail)
            check("rankin_square",dcut*tail**2<=weighted**2)
# algebraic signal/model/correlation bridge and threshold, using real rational
# synthetic inputs; all inequalities are valid for complex inputs by triangle.
for _ in range(5000):
    m=rng.randrange(0,200)
    M,s,t,P,corr=[F(rng.randrange(-500,501),rng.randrange(1,51)) for _ in range(5)]
    signal=M+corr-P
    resid=signal-m*t
    error=abs(M-m*s)+m*abs(t-s)+abs(P)
    check("signal_identity",resid-corr==(M-m*s)+m*(s-t)-P)
    check("signal_error",abs(resid-corr)<=error)
    lam=abs(resid)*F(rng.randrange(0,11),10)
    check("threshold",lam-error<=abs(corr))
# Reference parameter exponents, in rational arithmetic.
for A in range(1,101):
    K=A+6; B=A+K+7
    check("log_exponents",K+4-B == -A-3 and 4-K == -A-2)
for k,v in counts.items(): print(k,v)
print("total",sum(counts.values()))
