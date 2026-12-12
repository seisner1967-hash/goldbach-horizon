"""Exact finite checks only; no proof of external results."""
from collections import Counter
from itertools import product
from random import Random
from math import prod
rng=Random(26502)
counts=Counter()
for _ in range(1500):
    S=set(rng.sample(range(40),rng.randrange(0,13)))
    P=2*max(S,default=0)+1+rng.randrange(5)
    c=Counter(i+j for i in S for j in S)
    E=sum(x*x for x in c.values())
    assert E==sum(c[n]**2 for n in range(P))
    counts["energy_truncation"]+=1
    assert E==sum(a+b==c+d for a,b,c,d in product(S,repeat=4))
    counts["energy_quadruples"]+=1
for _ in range(3000):
    U=set(rng.sample(range(-30,31),rng.randrange(1,13)))
    V=set(rng.sample(range(-30,31),rng.randrange(1,13)))
    n=max(len(U),len(V))+rng.randrange(5)
    uv=len({u+v for u in U for v in V})
    uu=len({a+b for a in U for b in U})
    t=max((n+len(U)-1)//len(U),(n+len(V)-1)//len(V),(uv+n-1)//n)
    assert uu*len(V)<=uv**2
    counts["ruzsa"]+=1
    assert uu<=t**4*len(U)
    counts["bsg_conversion"]+=1
for _ in range(3000):
    d=rng.randrange(5)
    r=[rng.randrange(4) for i in range(d)]
    v=[rng.randrange(-12,13) for i in range(d)]
    box=list(product(*(range(-k,k+1) for k in r)))
    P={sum(a*b for a,b in zip(x,v)) for x in box}
    assert 0 in P
    counts["gap_zero"]+=1
    assert len(P)<=prod(2*k+1 for k in r)
    counts["gap_card"]+=1
    for i,k in enumerate(r):
        assert all(j*v[i] in P and -j*v[i] in P for j in range(k+1))
    counts["signed_axes"]+=1
    if len(P)==len(box):
        assert all(k==0 or v[i]!=0 for i,k in enumerate(r))
        M=max(r,default=0)+1
        q=abs(v[r.index(M-1)]) if M>1 else 1
        assert q>0 and {q*j for j in range(M)}<=P
        assert len(P)<=(2*M)**d
        counts["proper_direction"]+=1
for _ in range(3000):
    A=set(rng.sample(range(-20,21),rng.randrange(1,9)))
    D={a-b for a in A for b in A}
    AA={a+b for a in A for b in A}
    assert {x+y for x in D for y in D}=={x-y for x in AA for y in AA}
    counts["difference_identity"]+=1
    q=rng.randrange(1,1000); J=rng.randrange(1,100)
    X=3*q*J+rng.randrange(1000)
    assert q<=q*J<=X and q<=X and q*J<=2*X
    counts["restricted_prachar_domain"]+=1
for key,val in sorted(counts.items()): print(key,val)
print("TOTAL",sum(counts.values()))
