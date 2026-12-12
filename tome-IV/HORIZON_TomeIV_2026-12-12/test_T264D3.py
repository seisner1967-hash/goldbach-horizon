"""Exact finite regression tests, not Lean proofs or tests of GRH/Prachar."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from random import Random
rng = Random(26403)
counts = Counter()
def check(tag, condition):
    assert condition, tag
    counts[tag] += 1

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

def population(c, n):
    if c == 'prime':
        return {r for r in range((n+2)//3, 2*n//3+1) if prime(r)}
    return {p*q for p in range(2, isqrt(2*n//3)+1) if prime(p) and p**3 > n
            for q in range(p, (2*n//3)//p+1) if prime(q) and (n+2)//3 <= p*q <= 2*n//3}

def change(x,h,r):
    return 2*(h+1)+(h//(r*r)+1)*(2*x//r+1)

def cubert(n):
    r=1
    while (r+1)**3 <= n: r+=1
    return r

for _ in range(1500):
    x=rng.randint(1,1200); h=rng.randint(1,2*x); n=rng.randint(x,2*x)
    r=rng.randint(1,cubert(x)); i=(n-x)//h; a=x+i*h
    check('grid', 0 <= i <= x//h and x<=a<=n and n-a<h)
    check('monotonicity',change(x,n-a,r)<=change(x,h,r))
    for c in ['prime','semi']:
        check('population_grid',len(population(c,a)^population(c,n))<=change(x,h,r))

for _ in range(1000):
    x=rng.randint(200,15000); q=rng.randint(1,x//200); h=rng.randint(1,x//(200*q)); a=rng.randint(x,2*x)
    k=rng.randrange(h); n=a+q*k; t=cubert(x)
    # Check support for all central integers; endpoint sufficient.
    check('reflection_support', (a+2)//3>0 and 2*a//3+q*h<=a)
    K=F(rng.randint(0,1000),rng.randint(1,100))
    check('scaled_step_budget',K*q/x<=K/(100*2*h))
    if n<=2*x:
        # Direct population tests at lower scales to keep the test lightweight.
        if x<=3000:
            for c in ['prime','semi']:
                check('population_progression',len(population(c,a)^population(c,n))<=change(x,q*h,t))
        check('span',n-a<=q*h)

for _ in range(4000):
    lam=F(rng.randint(0,100),4); sign=rng.choice([-1,1]); v=sign*(lam+F(rng.randint(0,100),4))
    e=F(rng.randint(-100,100),100)*lam/4; f=F(rng.randint(-100,100),100)*lam/4
    check('threshold',abs(v+e+f)>=lam/2)
    h=rng.randint(1,30); vals=[F(rng.randint(-50,50),4) for _ in range(h)]
    B=[k for k in range(h) if abs(vals[k])>=lam/2]
    check('bad_count',len(B)*(lam/2)**2<=sum(z*z for z in vals))

for tag,n in sorted(counts.items()): print(f'{tag}: {n}')
print(f'Total exact checks: {sum(counts.values())}')
