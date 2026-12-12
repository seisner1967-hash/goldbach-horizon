"""Regression checks: exact Farey bins and numerical chord/resonance/Schwartz signs.
No test is a proof of GRH, an estimate for primes, or a Lean kernel check."""
from fractions import Fraction as F
from math import gcd, floor, pi, exp, sqrt, log
import cmath, random
rng = random.Random(26402)
counts = dict(separation_exact=0, side_bins_exact=0, harmonic_bound_exact=0,
              gap_stable_exact=0, chord_float=0, resonance_float=0, transfer_float=0, geom_float=0)
for D in range(1, 22):
    pts = [F(a,d) for d in range(1,D+1) for a in range(d) if gcd(a,d)==1]
    Q = D*D
    for q in [1,2,3,5,11,2*D+1]:
        for a in range(q):
            if gcd(a,q)!=1: continue
            for b in [F(0), F(1, 2*D*q), -F(1, 2*D*q)]:
                sides = [[], []]
                for t in pts:
                    u = F(a,q)+t
                    if u.denominator == 1: continue # exclude the exact rational resonance
                    v = (u+b)%1
                    rho = min(v,1-v)
                    assert rho >= F(1,2*D*q)
                    counts['separation_exact'] += 1
                    side = int(v>F(1,2))
                    sides[side].append(rho)
                for side in sides:
                    bins = [floor(Q*rho) for rho in side]
                    assert len(bins)==len(set(bins))
                    counts['side_bins_exact'] += len(bins)
                    for rho, j in zip(side,bins):
                        assert F(1,rho) <= (2*D*q if not j else F(Q,j))
                    assert sum((1/r for r in side), F(0)) <= 2*D*q+Q*sum((F(1,j) for j in range(1,Q+1)),F(0))
                    counts['harmonic_bound_exact'] += 1
for _ in range(3000):
    s=F(rng.randint(0,100),100)
    t=(s+F(rng.randint(0,100),100))*rng.choice([-1,1])
    b=s*F(rng.randint(-50,50),100)
    assert abs(t+b)>=s/2
    counts['gap_stable_exact']+=1
for _ in range(2000):
    r=rng.random(); t=rng.uniform(-.5,.5); z=cmath.exp(2j*pi*t)
    assert abs(1-z)<=2*abs(1-r*z)+1e-12
    assert abs(1-r*z)+1e-12>=2*abs(t)
    counts['chord_float']+=1
    X=256+10**rng.uniform(0,6); q=rng.randint(1,int(sqrt(X)))
    b=rng.uniform(-2,2)/(q*sqrt(X)); z=1/X-2j*pi*b
    assert abs(1/(1-cmath.exp(-z))-1/z) <= 1+1e-4
    counts['resonance_float']+=1
# Shifted Gaussian (Schwartz, not compact). Nonzero shift makes the sign test meaningful.
# Composite trapezoid rule tests alpha - t/X in multiplier_identity.
for _ in range(40):
    X=rng.uniform(3,20); alpha=rng.random(); a=[complex(rng.random(),rng.random()) for _ in range(8)]
    shift=rng.uniform(.2,1.2)
    lhs=sum(c*cmath.exp(2j*pi*n*alpha)*exp(-pi*(n/X)**2)*cmath.exp(-2j*pi*shift*n/X) for n,c in enumerate(a))
    step=.01
    rhs=step*sum(exp(-pi*(t-shift)**2)*sum(c*cmath.exp(2j*pi*n*(alpha-t/X)) for n,c in enumerate(a)) for t in [step*j for j in range(-650,651)])
    assert abs(lhs-rhs)<1e-9
    counts['transfer_float']+=1
for _ in range(100):
    D=rng.randint(1,8); alpha=rng.random(); r=rng.uniform(0,.8)
    pairs=[(complex(rng.random(),rng.random()),F(a,d)) for d in range(1,D+1) for a in range(d) if gcd(a,d)==1]
    lhs=sum(sum(c*cmath.exp(2j*pi*float(t)*n) for c,t in pairs)*r**n*cmath.exp(2j*pi*alpha*n) for n in range(200))
    rhs=sum(c/(1-r*cmath.exp(2j*pi*(alpha+float(t)))) for c,t in pairs)
    assert abs(lhs-rhs)<1e-9
    counts['geom_float']+=1
for name,n in counts.items(): print(name,n)
print('total',sum(counts.values()))
