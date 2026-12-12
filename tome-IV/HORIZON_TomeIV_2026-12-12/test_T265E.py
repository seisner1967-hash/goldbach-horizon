"""Exact finite and scalar checks; no PNT or asymptotic claim is tested."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from math import isqrt
rng=Random(26505)
c=Counter()
limit=3000
prime=[True]*(limit+1)
prime[0]=prime[1]=False
for p in range(2,isqrt(limit)+1):
    if prime[p]:
        for k in range(p*p,limit+1,p): prime[k]=False
for n in range(limit+1):
    pop={p for p in range((n+2)//3,2*n//3+1) if prime[p]}
    low={p for p in range(1,n//3+1) if prime[p]}
    hi={p for p in range(1,2*n//3+1) if prime[p]}
    assert hi-low <= pop
    c['half_open_window']+=1
    assert pop == {p for p in range(n+1) if prime[p] and n<=3*p<=2*n}
    c['exact_central_window']+=1
    exc=n%2==0 and not any(prime[p] and prime[n-p] for p in range(n+1))
    if exc:
        assert not any(prime[n-p] for p in pop)
        c['actual_exception_implication']+=1
    # If a central representation exists, the ordinary predicate must be false.
    if n%2==0 and any(prime[n-p] for p in pop): assert not exc
    c['representation_implication']+=1
# Artificial prime masks to exercise the no-representation implication nonvacuously.
for _ in range(3000):
    n=2*rng.randrange(1,100)
    P={p for p in range(2,n+1) if rng.randrange(5)==0}
    pop={p for p in P if n<=3*p<=2*n}
    exc=not any(n-p in P for p in P)
    if exc: assert all(n-p not in P for p in pop)
    c['synthetic_predicates']+=1
    # exact nonnegative substitute for log weights, testing set-sum bounds
    w={p:rng.randrange(0,101) for p in P}
    lo={p for p in P if 3*p<=n}; hi={p for p in P if 3*p<=2*n}
    assert sum(w[p] for p in hi)-sum(w[p] for p in lo)<=sum(w[p] for p in pop)<=100*len(pop)
    c['weighted_window']+=1
for _ in range(5000):
    n=rng.randrange(1,100000)
    a=F(21*n,60)-F(rng.randrange(0,n+1),100)
    b=F(38*n,60)+F(rng.randrange(0,n+1),100)
    assert b-a >= F(17*n,60)>F(n,4)
    c['pnt_scalar_margin']+=1
    x=rng.randrange(2,100000); n=rng.randrange(x+1,2*x+1)
    L=F(rng.randrange(9,200)); LN=L*F(rng.randrange(100,201),100)
    m=F(n,4*LN)+F(rng.randrange(100),10)
    a=rng.randrange(2,7)
    assert F(x,L**a)<F(x,8*L)<=F(n,4*LN)<=m
    sing=F(rng.randrange(10,100),10)
    assert F(x,L**a)<abs(-sing*m)
    c['threshold_scalar']+=1
for k,v in c.items(): print(k,v)
print('TOTAL',sum(c.values()))
