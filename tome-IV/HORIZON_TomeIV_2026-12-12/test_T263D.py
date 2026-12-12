"""Independent tests: integer Ramanujan formula, rational prefix energy;
complex floating point is used only for the arbitrary-coefficient sieve test.
No external dependencies, no network access."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, pi
from cmath import exp
from random import Random

@lru_cache(None)
def divisors(d):
    return tuple(k for k in range(1,d+1) if d%k==0)
@lru_cache(None)
def mu(d):
    if d==1: return 1
    return -sum(mu(k) for k in divisors(d) if k<d)
@lru_cache(None)
def phi(d):
    return sum(gcd(a,d)==1 for a in range(d))
@lru_cache(None)
def ram(d,k):
    return sum(t*mu(d//t) for t in divisors(gcd(d,k)))

def row_energy(d,m,J):
    return J*phi(d)+2*sum((J-h)*ram(d,m*h%d) for h in range(1,J))

rows=periods=prefix=gram=0
for d in range(1,61):
    for m in range(0,81):
        if m%d==0: continue
        v=d//gcd(d,m)
        assert v>1
        for J in (0,1,v-1,v,v+1,2*v+3,41):
            r=J%v
            assert len({m*(v*(J//v)+j+1)%d for j in range(r)})==r
            periods+=1
            e=row_energy(d,m,J)
            # The reduced sum is unchanged by deleting full periods.
            assert e==row_energy(d,m,r)
            assert 0<=e<=d*r<=d*J
            rows+=1

for D in range(0,15):
    for m in range(0,31):
        ds=[d for d in range(1,D+1) if m%d]
        bound=sum((Q(d*mu(d)**2,phi(d)**2) for d in ds),Q(0))
        def model(n):
            return sum((Q(mu(d)*ram(d,n%d),phi(d)) for d in ds),Q(0))
        for J,s,N in [(0,0,0),(1,0,1),(3,7,19),(9,5,21),(21,30,32)]:
            exact=sum((sum((model(s+x+m*(j+1)) for j in range(J)),Q(0))**2 for x in range(N)),Q(0))
            assert exact <= (N+D**4)*J*bound
            prefix+=1

rng=Random(263)
for _ in range(160):
    D=rng.randrange(1,11); s=rng.randrange(30); N=rng.randrange(1,75)
    A=[(d,a) for d in range(1,D+1) for a in range(d) if gcd(d,a)==1 and rng.random()<0.65]
    c=[complex(rng.randint(-5,5),rng.randint(-5,5)) for p in A]
    val=sum(abs(sum(w*exp(2j*pi*a*(s+x)/d) for (d,a),w in zip(A,c)))**2 for x in range(N))
    b=(N+D**4)*sum(abs(w)**2 for w in c)
    assert val<=b+1e-7*max(1,b)
    gram+=1
print('Exact modular injectivity:',periods)
print('Exact row energies:',rows)
print('Exact rational prefix bounds:',prefix)
print('Floating-point arbitrary complex coefficient tests:',gram)
print('Total:',periods+rows+prefix+gram)
