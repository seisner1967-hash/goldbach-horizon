"""Exact finite regression checks; no GRH, no Lean checking, no floating point."""
from fractions import Fraction as F
from math import gcd, isqrt
from random import Random
from collections import Counter
r=Random(264205)
counts=Counter()
def check(name, cond):
    assert cond, name
    counts[name]+=1

def prime(n): return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def pp(n):
    for p in range(2,isqrt(n)+1):
        if prime(p):
            k=p*p
            while k<n: k*=p
            if k==n:return True
    return False

def classes(S,d,w): return {b:sum((w(n) for n in S if n%d==b),F(0)) for b in range(d) if gcd(b,d)==1}
def center(A,b): return A[b]-sum(A.values())/len(A)

for _ in range(8000):
    Y=r.randint(1,150); l=r.randint(0,Y); u=r.randint(l,Y); H=r.randint(1,Y); d=r.randint(1,60); b=r.randrange(d)
    B=set(range(max(0,l-H),l+1))|set(range(u,u+H+1))
    check('edge_card_exact',sum(n%d==b for n in B)<=2*(F(H,d)+2))
    z=list(range(l,u+1)); z2=[l+k for k in range(u+1-l)]
    check('sharp_reindex_exact',z==z2)
    # Piecewise linear surrogate, only used to test support and perturbation algebra.
    def win(n): return min(F(1),max(F(0),F(n-l+H,H)))*min(F(1),max(F(0),F(u+H-n,H)))
    n=r.randrange(2*Y+1)
    check('support_exact', 0<=win(n)<=1 and (not(l<=n<=u) or win(n)==1) and (n in B or win(n)==int(l<=n<=u)))
    S=range(2*Y+1)
    wt=lambda n:F((n%13)+1)
    V=classes(S,d,lambda n:wt(n)*int(l<=n<=u)); W=classes(S,d,lambda n:wt(n)*win(n))
    for c in V:
        check('class_boundary_exact',abs(V[c]-W[c])<=13*sum(n%d==c for n in B))
        check('centered_boundary_exact',abs(center(V,c))<=abs(center(W,c))+4*13*(F(H,d)+2))
    check('reduced_group_exact',sum(V.values())==sum(wt(n) for n in S if gcd(n,d)==1 and l<=n<=u))

for Y in range(1,501):
    B={p**k for p in range(1,isqrt(Y)+1) for k in range(1,Y.bit_length())}
    P={n for n in range(1,Y+1) if pp(n)}
    check('proper_power_support_exact',P<=B)
    check('proper_power_rectangle_exact',len(B)<=isqrt(Y)*(Y.bit_length()-1))

for _ in range(4000):
    n=r.randrange(1,70); z=[F(r.randint(-10,10),r.randint(1,10)) for _ in range(n)]
    logsur=[F(k+2) for k in range(n)]
    p=[F(0)]
    for a,b in zip(z,logsur):p.append(p[-1]+a*b)
    check('abel_unweight_exact',abs(sum(z))<=max(map(abs,p))/logsur[0])

for N in range(20,701):
    l=(N+2)//3; u=2*N//3
    P=[p for p in range(2,isqrt(u)+1) if prime(p) and p**3>N]
    rows={p:[q for q in range(max(p,(l+p-1)//p),u//p+1) if prime(q)] for p in P}
    products=[p*q for p,Q in rows.items() for q in Q]
    direct={n for n in range(l,u+1) if any(prime(p) and p**3>N and n%p==0 and n//p>=p and prime(n//p) for p in range(2,isqrt(n)+1))}
    check('semi_population_exact',set(products)==direct and len(products)==len(direct))
    for d in range(1,min(12,isqrt(isqrt(N)))+1):
        for b in range(d):
            if gcd(b,d)!=1:continue
            # For d=1 Python's inverse modulo 1 is 0 (the single class).
            full=classes(products,d,lambda _:F(1))
            terms=[]
            for p,Q in rows.items():
                assert gcd(p,d)==1
                A=classes(Q,d,lambda _:F(1))
                terms.append(center(A,(b*pow(p,-1,d))%d))
            check('semi_centered_exact', center(full,b)==sum(terms))
for k,v in counts.items():print(k,v)
print('total',sum(counts.values()))
