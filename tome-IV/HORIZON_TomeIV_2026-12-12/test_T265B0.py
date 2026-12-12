"""Deterministic exact tests for the new finite interfaces; no Lean execution."""
from random import Random
from collections import Counter
rng=Random(2650)
counts=Counter()
def check(name, b):
    assert b, name
    counts[name]+=1
for H in range(1,151):
    for h in range(1,H+1):
        m=H//h
        cells=[list(range(i*h,H if i+1==m else (i+1)*h)) for i in range(m)]
        check('balanced partition', sum(cells,[])==list(range(H)))
        check('balanced lengths',all(h<=len(c)<2*h for c in cells))
        check('balanced labels',all(min(n//h,m-1)==i for i,c in enumerate(cells) for n in c))
        S={i for i in range(H) if rng.randrange(4)==0}
        check('balanced density',any(len(S)*len(c)<=H*len(S.intersection(c)) for c in cells))
for _ in range(2000):
    I=range(rng.randrange(1,15)); H=rng.randrange(1,30)
    q=rng.randrange(1,10)
    bases=[(H+1)*q*i-rng.randrange(1) for i in I]
    P={(i,j) for i in I for j in range(H)}
    A={bases[i]+q*j for i,j in P if rng.randrange(3)==0}
    S={(i,j) for i,j in P if bases[i]+q*j in A}
    check('proper slice',len({bases[i]+q*j for i,j in P})==len(P))
    check('slice density',any(len(S)<=len(I)*sum((i,j) in S for j in range(H)) for i in I))
for _ in range(3000):
    A={rng.randrange(-50,51) for _ in range(rng.randrange(1,20))}
    Q={rng.randrange(-50,51) for _ in range(rng.randrange(1,20))}
    T={a-b for a in A for b in Q}|{rng.randrange(-100,101)}
    hits=[sum(t+b in A for b in Q) for t in T]
    check('translation count',sum(hits)==len(A)*len(Q))
    check('translation density',len(A)*len(Q)<=len(T)*max(hits))
for _ in range(10000):
    q=rng.randrange(1,1000); H=rng.randrange(2,1000)
    diam=q*(H-1)+rng.randrange(1000)
    cap=rng.randrange(1,100000)
    h=min(H,cap*(H-1)//diam)
    check('direction span',q*h<=cap)
for _ in range(3000):
    H=rng.randrange(1,100); q=rng.randrange(1,20); t=rng.randrange(-50,51)
    B={k for k in range(H) if t+q*k>=0 and rng.randrange(3)==0}
    if not B: continue
    k0=min(B); a=t+q*k0; C={k-k0 for k in B}; S={t+q*k for k in B}
    check('reanchor cardinal',len(C)==len(B) and C<=set(range(H)))
    check('reanchor values',a in S and {a+q*j for j in C}==S)
for k,v in counts.items(): print(f'{k}: {v}')
print('TOTAL:',sum(counts.values()))
