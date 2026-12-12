#!/usr/bin/env python3
"""Exact arithmetic tests of scalar reductions, not a Lean proof or GRH check.
The tail checks use small generic constants in place of enormous C_18.
The prefix/reflection constants exp(6), pi, 3/log(2) are represented by
positive rational test parameters. Square-root comparisons are squared.
"""
from fractions import Fraction as Q
from math import isqrt
from random import Random
from collections import Counter
r=Random(26501)
counts=Counter()
def check(name, x):
    assert x, name
    counts[name]+=1
for h in range(1,10001):
    R=isqrt(h)
    check('sqrt', 1<=R<=h and R*R<=h and h<=4*R*R)
    check('scale', R**8<=h**4)
for _ in range(4000):
    X=r.randint(1,10**8); h=r.randint(1,isqrt(isqrt(X))); R=isqrt(h)
    q=r.randint(1,X//h); m=r.randint(1,q*R); C=r.randint(1,30)
    # Build an instance satisfying the criterion (not the actual cutoff).
    D=1
    while (D+1)**72<C**8*X**17: D*=2
    check('tailcriterion', (C*X*R**9)**8 <= (D+1)**72)
    check('tailninth', C*m*R**9 <= (D+1)**9)
    # Algebraic order comparison with exact rational sample tails.
    delta=Q(r.randint(0,100),100*R)
    check('tailcancel', ((D+1)*delta*R)**9<=(D+1)**9 and delta<=Q(1,R))
for _ in range(5000):
    X=r.randint(1,10000); Y=r.randint(1,2*X); D=r.randint(1,isqrt(isqrt(X)))
    R=r.randint(1,100); C=Q(r.randint(0,100),10); F=Q(r.randint(0,100),10)
    L=Q(r.randint(10,100),10); e=Q(r.randint(1,1000),10)
    logs=[Q(r.randint(0,100),100)*L for _ in range(4)]
    scales=sorted({Y//8,Y//4,Y//2,Y}); logs=logs[:len(scales)]
    terms=sum(C*z*R*l**4 for z,l in zip(scales,logs))
    de=F*X*L**4/R; logD=Q(r.randint(0,100),100)*L
    prefix=4*(terms+R**2*de)+12*R**2*Y*Q(1,R)+2*(2*Y+1+D**4)*R*e*logD
    pc=32*C+4*F+24+12*e
    check('prefix', prefix<=pc*X*R*L**4)
    H=r.randint(1,100); c=Q(r.randint(0,30),10); pi=Q(r.randint(1,50),10)
    refl=2*(1+c*c)*4*(2*H)**2*2*(1+(2*pi)**2)*prefix
    rc=64*(1+c*c)*(1+(2*pi)**2)*pc
    check('reflection',refl<=rc*H**2*X*R*L**4)
for _ in range(5000):
    X=r.randint(1,100000); H=r.randint(1,10000); R=isqrt(H); L=Q(r.randint(10,100),10)
    A=r.randint(0,12); M=Q(r.randint(0,100),10); F=Q(r.randint(0,100),10)
    B=M*X/L*Q(r.randint(0,100),100); lam=Q(X)/L**A
    lhs=F*H**2*X*R*L**4*H*B
    rhs_coeff=R**2*H**2*8*F*M*L**(2*A+3)*(lam/2)**2
    check('rarity', lhs>=0 and rhs_coeff>=0 and lhs**2<=rhs_coeff**2*H)
for k in sorted(counts): print(f'{k}: {counts[k]}')
print('TOTAL',sum(counts.values()),'exact checks')
