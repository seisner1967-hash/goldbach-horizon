"""Exact checks of rational separation and scalar log replacement; not a GRH test."""
from fractions import Fraction as F
from math import gcd, isqrt, log, sqrt, pi, exp
from random import Random
import cmath
rng=Random(264)
counts={"separation_exact":0,"rank_exact":0,"reciprocal_exact":0,"log_scalar_float":0,"matching_kernel_float":0}
for D in range(1,19):
    pts={F(a,d) for d in range(1,D+1) for a in range(d) if gcd(a,d)==1}
    assert len(pts)<=D*D
    for _ in range(30):
        X=(4*D+rng.randint(0,30))**2
        q=rng.randint(1,isqrt(X)); a=rng.randrange(q)
        while gcd(a,q)!=1: a=rng.randrange(q)
        center=F(a,q); b=F(rng.randint(-20,20),10*q*isqrt(X)); alpha=center+b
        other=pts-{(-center)%1}
        ds=sorted(min((alpha+t)%1,(-alpha-t)%1) for t in other)
        for j,r in enumerate(ds):
            assert r>=F(1,2*q*D); counts['separation_exact']+=1
            assert r>=F(j,2*D*D); counts['rank_exact']+=1
        if ds:
            assert sum((1/r for r in ds),F(0))<=2*q*D+2*D*D*sum((F(1,j) for j in range(1,len(ds))),F(0)); counts['reciprocal_exact']+=1
for _ in range(1000):
    X=exp(rng.uniform(log(256),100)); q=rng.randint(1,max(1,isqrt(int(X))))
    b=rng.uniform(-2,2)/(q*sqrt(X)); z=complex(1/X,-2*pi*b); T=abs(z)*X
    assert log(q*(2+T))+2<=(log(3+4*pi)+3)*(1+log(X)); counts['log_scalar_float']+=1
# stable expm1 series for small z, validate bounded correction on |z|<=1;
# numerical regression only, not a proof of the uniform complex estimate.
for _ in range(500):
    z=complex(rng.uniform(.0001,.7),rng.uniform(-.7,.7))
    if abs(z)>1: z/=abs(z)
    assert abs(1/(1-cmath.exp(-z))-1/z)<1; counts['matching_kernel_float']+=1
for k,v in counts.items(): print(k,v)
print('total',sum(counts.values()))
