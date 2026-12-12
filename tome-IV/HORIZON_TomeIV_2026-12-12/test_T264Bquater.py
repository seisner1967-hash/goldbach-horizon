"""Regression only: exact rational arc coordinates; floating finite series.
Does not test GRH or certify Lean proofs."""
from fractions import Fraction as F
from math import gcd, isqrt, exp, pi, log, sqrt
import cmath
import random
from collections import Counter
c=Counter()
rng=random.Random(26404)
# Check canonical negative centers, including zero/one, negative alpha and periods.
for X in (256,257,511,1024,4096):
    M=isqrt(X)
    for q in range(1,M+1):
        for a in range(q):
            if gcd(a,q)!=1: continue
            for k in (-5,0,4):
                for b in (F(-1,(M+1)*q), F(0), F(1,(M+1)*q)):
                    alpha=b-F(a,q)+k
                    assert gcd(q-a,q)==1
                    assert alpha-(b+F(q-a,q))==k-1
                    assert alpha-(b-F(a,q))==k
                    assert b*b*X*q*q <= 1
                    assert abs(b)<=F(1,8)
                    for D in (1,M//4):
                        assert 4*D<=sqrt(X)
                        assert abs(b)<=F(1,2*D*q)
                        c['arc_geometry_exact']+=1
                    c['complement_exact']+=1
# Exact Dirichlet check on negative alpha; find rationals by nearest numerator.
for M in range(1,41):
    for j in range(-80,81):
        alpha=F(j,37)
        v=min((F(round(-alpha*q),q) for q in range(1,M+1)), key=lambda r:abs(alpha+r))
        # The nearest by absolute error need not attain the Dirichlet product bound;
        # select any witness satisfying it, not just the closest rational.
        ws=[F(round(-alpha*q),q) for q in range(1,M+1)]
        r=next(r for r in ws if abs(alpha+r)<=F(1,(M+1)*r.denominator))
        a=r.numerator%r.denominator; q=r.denominator; b=alpha+r
        assert gcd(a,q)==1 and 1<=q<=M
        assert (alpha-(b-F(a,q))).denominator==1
        c['dirichlet_exact']+=1
# Support at the left, finite truncation at the right, plateau for central convolution.
for X in range(1,301):
    for n in range(0,2*X+1):
        u=F(n,X)
        if 4*n<X: assert u<F(7,24)
        if 2*n>=3*X: assert u>F(33,24)
        c['support_exact']+=1
for N in range(1,301):
    for r in range((N+2)//3,2*N//3+1):
        # For X<=N<=2X, x=N-r belongs to the unit plateau.
        for X in {N,(N+1)//2}:
            assert F(1,3)<=F(N-r,X)<=F(4,3)
            c['plateau_exact']+=1
# Finite residual linearity and change of damping convention; not a prime estimate.
for _ in range(500):
    X=rng.uniform(256,4096); alpha=rng.uniform(-10,10); k=rng.randrange(-5,6)
    A=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for n in range(41)]
    B=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for n in range(41)]
    def tw(a,t): return sum(x*exp(-n/X)*cmath.exp(2j*pi*n*t) for n,x in enumerate(a))
    for n in range(41): assert abs(exp(-n/X)-exp(-1/X)**n)<1e-13
    assert abs(tw(A,alpha+k)-tw(A,alpha))<1e-9
    assert abs(tw([a-b for a,b in zip(A,B)],alpha)-(tw(A,alpha)-tw(B,alpha)))<1e-10
    c['damped_finite_float']+=1
for k,v in c.items(): print(k,v)
print('total',sum(c.values()))
