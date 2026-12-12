from collections import Counter
from fractions import Fraction
from random import Random
from math import isqrt
rng=Random(26402)
c=Counter()
def check(k,v):
    assert v,k
    c[k]+=1
M=5000
prime=[True]*(M+1); prime[0]=prime[1]=False
for p in range(2,isqrt(M)+1):
    if prime[p]:
        for j in range(p*p,M+1,p): prime[j]=False
minfac=list(range(M+1))
for p in range(2,M+1):
    if prime[p]:
        for j in range(p,M+1,p):
            if minfac[j]==j: minfac[j]=p

def population(n,semi):
    out=set()
    for r in range((n+2)//3,2*n//3+1):
        if not semi:
            if prime[r]: out.add(r)
        elif r>=4:
            p=minfac[r]; q=r//p
            if p<=q and prime[p] and prime[q] and p*q==r and n<p**3 and n<q**3: out.add(r)
    return out

def energy(S): return sum(v*v for v in Counter(a+b for a in S for b in S).values())
for _ in range(1800):
    X=rng.randrange(1,2400); n0=rng.randrange(X,2*X+1); n=rng.randrange(n0,2*X+1)
    R=1
    while (R+1)**3<=X: R+=1
    H=n-n0
    A=set(range((n0+2)//3,(n+2)//3+1))|set(range(2*n0//3,2*n//3+1))
    C={p for p in range(1,n+1) if n0<p**3<=n}
    check('boundary cardinal',len(A)<=2*(H+1))
    check('crossing cardinal',len(C)<=H//R**2+1)
    check('cube separation',all((q-p)*R**2<=q**3-p**3 for p in C for q in C if p<=q))
    for semi in (False,True):
        S=population(n,semi); T=population(n0,semi); diff=S^T
        check('support variation',len(diff)<=2*(H+1)+(H//R**2+1)*(2*X//R+1)*semi)
        if semi:
            check('crossing product inclusion',all(r in A or (minfac[r] in C and r//minfac[r]<=2*X//R) for r in diff))
        else: check('prime boundary inclusion',diff<=A)
    w=rng.randrange(1,2*X+1); i=(n-X)//w; anchor=X+i*w
    check('grid',0<=i<X//w+1 and anchor<=n<anchor+w)
for _ in range(2500):
    N=rng.randrange(1,40); S={n for n in range(N) if rng.randrange(2)}; W=rng.randrange(1,12)
    label={n:rng.randrange(W) for n in S}; cells=[{n for n in S if label[n]==i} for i in range(W)]
    a=[len(T) for T in cells]
    check('partition cardinal',sum(a)==len(S))
    check('fourth powers',len(S)**4<=W**3*sum(v**4 for v in a))
    check('energy superadditivity',sum(energy(T) for T in cells)<=energy(S))
    count=Counter(a+b for a in S for b in S)
    counts=[Counter(a+b for a in T for b in T) for T in cells]
    check('pair partition',all(sum(ct[n] for ct in counts)<=count[n] for n in range(2*N)))
    f=[rng.randrange(-9,10) for _ in range(N+1)]; f[0]=0
    T={n for n in range(N) if rng.randrange(2)}; U={n for n in range(N) if rng.randrange(2)}; n=rng.randrange(N)
    corr=lambda A:sum(f[max(0,n-r)] for r in A)
    check('quadratic freeze',(corr(T)-corr(U))**2<=sum(v*v for v in f)*len(T^U))
    z=[rng.randrange(-20,21) for _ in range(N)]; pos=[i for i in S if z[i]>=0]; neg=[i for i in S if z[i]<0]
    check('sign selection',2*max(len(pos),len(neg))>=len(S))
    lam=Fraction(rng.randrange(1,40),4); r=lam+rng.randrange(10); e=lam/4; z=r-e; w=z-e
    check('real threshold',abs(w)>=lam/2)
for k in sorted(c): print(f'{k}: {c[k]}')
print('TOTAL:',sum(c.values()),'exact checks')
