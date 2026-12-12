"""Exact regression checks of the finite combinatorial bridge, not Lean proofs."""
from fractions import Fraction as F
from math import gcd, isqrt
from collections import Counter
from random import Random
rng=Random(26426)
M=2000
prime=[True]*(M+1);prime[0]=prime[1]=False
for p in range(2,isqrt(M)+1):
    if prime[p]:
        prime[p*p:M+1:p]=[False]*((M-p*p)//p+1)
ps=[p for p in range(2,M+1) if prime[p]]
ct=Counter()
def coeff(d,b,n):
    phi=sum(gcd(d,a)==1 for a in range(d))
    return F(n%d==b)-F(gcd(n,d)==1,phi)
def lower(N,p): return max(p,((N+2)//3-1)//p+1)
def upper(N,p): return (2*N//3)//p
for N in range(1,1001):
    L=(N+2)//3; U=2*N//3
    outer=[p for p in ps if p<=N and p**3>N and lower(N,p)<=upper(N,p)]
    pairs=[(p,q) for p in outer for q in range(lower(N,p),upper(N,p)+1) if prime[q]]
    direct=[]
    for r in range(L,U+1):
        if r<4: continue
        p=next((p for p in ps if p<=isqrt(r) and r%p==0),None)
        if p is not None and prime[r//p] and N<p**3 and N<(r//p)**3:
            direct.append(r)
    assert sorted(p*q for p,q in pairs)==direct;ct['population_bijection']+=1
    assert len({p*q for p,q in pairs})==len(pairs);ct['no_duplicate']+=1
    for p,q in pairs:
        assert p==next(a for a in ps if (p*q)%a==0) and q==(p*q)//p;ct['canonical_pair']+=1
    for p in outer:
        assert 2<=lower(N,p)<=upper(N,p)<=N//p and p*p<=N;ct['row_scales']+=1
        assert p*p>N//p;ct['rough_scale']+=1
    for d in range(1,min(8, isqrt(N))+1):
        if d**3>N or d>=L: continue
        assert all(gcd(d,r)==1 for r in direct);ct['reduced_population']+=1
        for b in range(d):
            if gcd(b,d)!=1:continue
            rows=[]
            for p in outer:
                c=next(c for c in range(d) if p*c%d==b)
                assert gcd(c,d)==1
                rows.append(sum((coeff(d,c,q) for q in range(lower(N,p),upper(N,p)+1) if prime[q]),F(0)))
            lhs=sum((coeff(d,b,r) for r in direct),F(0))
            assert lhs==sum(rows,F(0));ct['centered_rows']+=1
            assert abs(lhs)<=sum(map(abs,rows));ct['triangle']+=1
for _ in range(10000):
    N=rng.randrange(1,M+1);p=rng.randrange(1,N+1);q=rng.randrange(1,N+1)
    assert (lower(N,p)<=q<=upper(N,p))==(p<=q and (N+2)//3<=p*q<=2*N//3);ct['row_endpoints']+=1
for d in range(1,65):
    for p in range(1,d+1):
        if gcd(p,d)!=1:continue
        image={p*c%d:c for c in range(d)}
        assert len(image)==d;ct['residue_permutation']+=1
        for b in range(d):
            if gcd(d,b)!=1:continue
            c=image[b]
            assert gcd(d,c)==1;ct['reduced_preimage']+=1
            q=rng.randrange(0,10000)
            assert coeff(d,b,p*q)==coeff(d,c,q);ct['coefficient_transport']+=1
for name,n in ct.items():print(name,n)
print('total',sum(ct.values()))
