"""Deterministic regression tests; no claim of analytic or kernel verification."""
from fractions import Fraction as F
from math import exp, log, pi, sqrt, gcd
from cmath import exp as cexp
from random import Random
from collections import Counter
rng = Random(264202)
c = Counter()

def check(kind, truth):
    assert truth, kind
    c[kind] += 1

def s(x):
    if x <= 0: return 0.0
    if x >= 1: return 1.0
    a, b = exp(-1/float(x)), exp(-1/float(1-x))
    return a/(a+b)

for a0 in range(0, 11):
    for b0 in range(a0, 11):
        for k in range(1, 11):
            a,b,d=F(a0,10),F(b0,10),F(k,20)
            for u0 in range(-20,41):
                u=F(u0,20)
                left,right=(u-a+d)/d,(b+d-u)/d
                if a<=u<=b:
                    check('plateau_exact',left>=1 and right>=1)
                if u<=a-d or u>=b+d:
                    check('support_exact',left<=0 or right<=0)
                if u<a or u>b:
                    check('boundary_exact', (u<=a-d or u>=b+d) or (a-d<u<a or b<u<b+d))
                w=s(left)*s(right)
                check('window_float',0<=w<=1)
                if a<=u<=b: check('window_float',w==1)
                if u<=a-d or u>=b+d: check('window_float',w==0)
for _ in range(10000):
    x=F(rng.randrange(10001),rng.randrange(1,101))
    check('cubic_exact',4*(1+x**3)-(1+x)**3==3*(x-1)**2*(x+1)>=0)
    m=F(rng.randrange(101),rng.randrange(1,101))
    p=m/(1+x**3)
    check('envelope_exact',(1+x)*p<=4*m/(1+x)**2)
for _ in range(1500):
    n=rng.randrange(0,60)
    z=[F(rng.randrange(-100,101),rng.randrange(1,20)) for j in range(n)]
    w=sorted([F(rng.randrange(100),rng.randrange(1,50)) for j in range(n+1)],reverse=True)
    prefixes=[F(0)]
    for v in z: prefixes.append(prefixes[-1]+v)
    val=sum((v*u for v,u in zip(z,w)),F(0))
    rhs=prefixes[-1]*w[-1]+sum((prefixes[j+1]*(w[j]-w[j+1]) for j in range(n)),F(0))
    check('abel_identity_exact',val==rhs)
    check('abel_monotone_exact',abs(val)<=max(map(abs,prefixes))*w[0])
    check('variation_exact',sum((w[j]-w[j+1] for j in range(n)),F(0))==w[0]-w[n])
for _ in range(3000):
    q=rng.randrange(1,80); b=rng.randrange(q)
    if gcd(b,q)!=1: continue
    S=set(rng.randrange(150) for i in range(80))
    W={n:F(rng.randrange(-20,21),rng.randrange(1,9)) for n in S}
    reduced=[a for a in range(q) if gcd(a,q)==1]
    A={a:sum((W[n] for n in S if n%q==a),F(0)) for a in reduced}
    check('centered_total_exact',sum(A.values())==sum((W[n] for n in S if gcd(n,q)==1),F(0)))
for _ in range(4000):
    Y=10**rng.uniform(0,6); t=rng.uniform(-3,3)*Y
    z=(1+2j*pi*t)/Y
    check('arc_geometry_float',abs(z)<=(1+2*pi*abs(t))/Y*(1+1e-12))
    T=abs(z)*Y
    if abs(z)<=1:
        check('mellin_float',abs(z)**(-0.5)*T<=sqrt(Y)*(1+2*pi*abs(t))*(1+1e-12))
        check('mellin_float',T<=Y*(1+1e-12))
    else:
        check('large_frequency_float',Y<=(1+2*pi)*(1+abs(t))*(1+1e-12))
    n=rng.randrange(0,200)
    check('phase_float',abs(exp(-n/Y)*cexp(-2j*pi*n*t/Y)-cexp(-z*n))<1e-11)
    r=exp(-1/Y)
    check('geometric_float',r/(1-r)<=Y*(1+1e-8))
for A in range(1,50):
    K=A+6; B=A+3*K+7
    check('parameters_exact',3*K+4-B < -A and 4-K < -A)
for kind, count in c.items(): print(kind,count)
print('total',sum(c.values()))
