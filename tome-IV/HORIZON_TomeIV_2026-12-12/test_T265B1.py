"""Finite regression only: not a proof of BSG, Sanders or Lean elaboration."""
from itertools import combinations
from random import Random
from collections import Counter
rng=Random(2651)
checks=Counter()
def ck(label, condition):
    assert condition, label
    checks[label]+=1
def add(A,B): return {a+b for a in A for b in B}
def sub(A,B): return {a-b for a in A for b in B}
for X in range(2,12):
    for m in range(1,min(5,X+1)+1):
        for a in combinations(range(X,2*X+1),m):
            A=set(a); A2=add(A,A); A3=add(A,A2); D=sub(A2,A2); T=sub(A3,A2)
            K=(len(A2)+m-1)//m
            ck('Pluennecke-Ruzsa integer budget',len(T)<=K**5*m)
            ck('Dyadic doubled difference bounds',all(-2*X<=x<=2*X for x in D))
            q=rng.randint(1,2*X)
            M=1
            while q*M in D: M+=1
            ck('Direction endpoint',q*(M-1)<=2*X)
            h=rng.randint(1,M); Q={q*j for j in range(h)}
            ck('Translation support',sub(A,Q)<=T)
            ck('Direction cardinal',len(Q)==h)
            hit,t=max((len(A&{t+x for x in Q}),t) for t in sub(A,Q))
            ck('Dense translate',h<=K**5*hit)
            B={j for j in range(h) if t+q*j in A}
            ck('Natural index count',len(B)==hit)
            k0=min(B); anchor=t+q*k0; C={j-k0 for j in B}
            ck('Reanchoring',anchor in A and len(C)==hit and all(0<=j<h and anchor+q*j in A for j in C))
for _ in range(10000):
    X=rng.randint(1,1000); q=rng.randint(1,100); M=rng.randint(2,200); V=rng.randint(1,2*X)
    h=min(M,V*(M-1)//(2*X))
    if q*(M-1)<=2*X and h>0:
        ck('Shortening and diameter',q*h<=V)
for _ in range(5000):
    m=rng.randint(1,1000); K=rng.randint(2,100); G=rng.randint(0,K*m); E=rng.randint(0,m**3)
    ck('Energy normalization',not(m**4<=G*E) or m**3<=K*E)
    h=rng.randint(1,10000); b=rng.randint(1,h); L=rng.randint(1,100)
    ck('Squared local obstruction',not(h<=K**5*b and b*b<=L*L*h) or h<=K**10*L*L)
for k,v in checks.items(): print(f'{k}: {v}')
print('Total:',sum(checks.values()))
