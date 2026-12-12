from fractions import Fraction as F
from sympy import divisors, factorint, totient, mobius, primerange
from math import prod

def g(n):
    f=factorint(n)
    return prod((F(2*p-1,(p-1)**2) for p in f), start=F(1)) if all(e==1 for e in f.values()) else F(0)

counts=[0,0,0,0]
for n in range(1,1001):
    phi=int(totient(n))
    assert sum(g(k) for k in divisors(n)) == F(n,phi)**2
    counts[0]+=1
for p in primerange(1,1001):
    assert 0<=g(p)/p<=F(6,p*p)
    counts[1]+=1
for D in [*range(1,101),128,200,256,500,720,1000]:
    H=sum(F(1,n) for n in range(1,D+1))
    B=sum(g(n)/n for n in range(1,D+1))
    E=prod((1+g(p)/p for p in primerange(1,D+1)),start=F(1))
    A=sum(F(n*int(mobius(n))**2,int(totient(n))**2) for n in range(1,D+1))
    R=sum(F(1,n)*sum(g(k) for k in divisors(n)) for n in range(1,D+1))
    Q=sum(g(k)/k*sum(F(1,l) for l in range(1,D//k+1)) for k in range(1,D+1))
    assert A<=R==Q<=B*H
    counts[2]+=1
    # rational stronger bound on finite product: 1+g(p)/p <= (1-1/p²)^(-6)
    assert B<=E<=64
    assert sum(F(1,n*n) for n in range(2,D+1)) <= 1-F(1,D)
    counts[3]+=1
print('Euler identity:',counts[0])
print('Local bounds:',counts[1])
print('Divisor rearrangement:',counts[2])
print('Finite product and reciprocal squares:',counts[3])
print('Total:',sum(counts))
