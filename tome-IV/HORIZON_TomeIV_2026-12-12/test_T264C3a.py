"""Exact rational regression tests; not a proof of the Lean declarations."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod, isqrt
from itertools import combinations
from random import Random
C=Counter(); rng=Random(26403)
def check(k,b):
    assert b,k
    C[k]+=1
M=400
divs=[[] for _ in range(M+1)]
for d in range(1,M+1):
    for n in range(d,M+1,d): divs[n].append(d)
pr=[n for n in range(2,M+1) if len(divs[n])==2]
mu=[0]*(M+1); mu[1]=1
for n in range(2,M+1): mu[n]=-sum(mu[e] for e in divs[n][:-1])
phi=[0]+[sum(gcd(a,n)==1 for a in range(n)) for n in range(1,M+1)]
def ram(d,n): return sum(e*mu[d//e] for e in divs[d] if n%e==0)
def wt(d,n): return Q(abs(mu[d]),phi[d])*sum(abs(ram(d,n-b)) for b in range(d) if gcd(b,d)==1)
def loc(n,p): return Q(1,p-1) if n%p==0 else -Q(1,(p-1)**2)
def trunc(n,d): return sum((Q(mu[q]**2,phi[q]**2)*ram(q,n) for q in range(1,d+1)),Q(0))
for d in range(1,151):
    for e in divs[d]:
        for b in range(e):
            check('full_classes',sum(x%e==b for x in range(d))==d//e)
        for n in (0,1,d-1,d,d+1,rng.randrange(1000)):
            check('reflected_classes',sum((n+d-b)%e==0 for b in range(d))==d//e)
    for n in (0,1,d-1,d,d+1,rng.randrange(1000)):
        row=[ram(d,n-b) for b in range(d)]
        check('row_L1',sum(map(abs,row))<=d*len(divs[d]))
        check('signed_period',row==[ram(d,n+d-b) for b in range(d)])
        check('reduced_weight',wt(d,n)<=Q(d,phi[d])*len(divs[d]))
for d in range(1,301):
    harm=sum((Q(1,n) for n in range(1,d+1)),Q(0))
    count=sum(len(divs[n]) for n in range(1,d+1))
    weighted=sum((Q(len(divs[n]),n) for n in range(1,d+1)),Q(0))
    check('divisor_pairs_count',count==sum(d//a for a in range(1,d+1)))
    check('divisor_pairs_harmonic',weighted==sum((Q(1,a*b) for a in range(1,d+1) for b in range(1,d//a+1)),Q(0)))
    check('divisor_count_budget',count<=d*harm)
    check('divisor_harmonic_budget',weighted<=harm**2)
for n in range(0,101):
    for d in range(1,81):
        check('squarefree_coeff',Q(mu[d]**2,phi[d]**2)*ram(d,n)==(prod((loc(n,p) for p in pr if d%p==0),start=Q(1)) if mu[d] else 0))
# enumerate supports for small prime cutoffs; P can differ from D
for P in (2,3,5,7,11,13,17,19,23,29):
    ps=[p for p in pr if p<=P]
    supports=[(prod(s),s) for k in range(len(ps)+1) for s in combinations(ps,k)]
    for n in range(1,51):
        terms=[(m,prod((loc(n,p) for p in s),start=Q(1))) for m,s in supports]
        allprod=prod((1+loc(n,p) for p in ps),start=Q(1))
        check('product_expansion',allprod==sum((a for m,a in terms),Q(0)))
        if n%2==0: check('finite_positive',allprod>=Q(P,P-1))
        for D in sorted({1,2,P//2,P}):
            if D>P: continue
            tr=sum((a for m,a in terms if m<=D),Q(0))
            check('two_cutoff_bridge',tr==trunc(n,D))
            tail=sum((abs(a) for m,a in terms if m>D),Q(0))
            check('tail_triangle',abs(allprod-tr)<=tail)
            # Exact rational check of Rankin inequality with ceil sqrt weights.
            weighted=sum((Q(isqrt(m)+(isqrt(m)**2<m))*abs(a) for m,a in terms),Q(0))
            check('rankin_squared',D*abs(allprod-tr)**2<=weighted**2)
for k,v in C.items():print(k,v)
print('total',sum(C.values()))
