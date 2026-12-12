from fractions import Fraction
from math import prod
from itertools import product

def factor(n):
    f = {}
    p = 2
    while p*p <= n:
        while n%p == 0:
            f[p] = f.get(p,0)+1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n,0)+1
    return f

def C(k):
    return (k**k)**(2**k)

counts = dict(local=0,tau=0,ratio=0,tail=0,scaled=0)
for k,p,e in product(range(1,9),[2,3,5,7,11,17,31,67,257],range(51)):
    assert (e+1)**k <= k**k*p**e
    if p >= 2**k:
        assert (e+1)**k <= p**e
    counts['local'] += 1
for n in list(range(1,1001))+[2**12*3**8*5**3, 2**20, 3**17, 2*3*5*7*11*13*17*19]:
    f = factor(n)
    tau = prod(e+1 for e in f.values())
    phi = prod((p-1)*p**(e-1) for p,e in f.items())
    assert Fraction(n,phi) <= tau
    counts['ratio'] += 1
    for k in range(1,7):
        assert tau**k <= C(k)*n
        counts['tau'] += 1
    # Delta only has squarefree terms; generate them exactly.
    sf = [(1,1)]
    for p in f:
        sf += [(d*p, t*(p-1)) for d,t in sf]
    for D in sorted({0,1,2,5,10, n//4, n}):
        delta = sum((Fraction(1,t) for d,t in sf if d>D), Fraction(0))
        assert delta <= Fraction(tau*tau,D+1)
        counts['tail'] += 1
        for k in (1,2,3,4):
            assert ((D+1)*delta)**k <= C(2*k)*n
            counts['scaled'] += 1
for k,v in counts.items():
    print(k,v)
print('total',sum(counts.values()))
