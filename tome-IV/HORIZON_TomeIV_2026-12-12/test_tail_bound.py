"""Exact rational tests for T263-A; finite tests are not a proof."""
from fractions import Fraction
from math import isqrt
from sympy import totient, mobius

def divisors(m):
    ds = set()
    for d in range(1, isqrt(m)+1):
        if m % d == 0:
            ds.update((d, m//d))
    return sorted(ds)

# Include smooth, prime-power and mixed moduli well beyond the small cases.
moduli = sorted(set(range(1, 501)) | {2**j for j in range(1, 20)} |
               {3**j for j in range(1, 13)} | {210, 2310, 30030, 510510, 9699690, 999983})
checks = 0
cross_checks = 0
for m in moduli:
    ds = divisors(m)
    phi = int(totient(m))
    for d in ds:
        assert d * phi <= m * int(totient(d)), (m,d)
        cross_checks += 1
    terms = {d: Fraction(int(mobius(d))**2, int(totient(d))) for d in ds}
    for D in sorted({0, m+1, *ds, *(d-1 for d in ds)}):
        tail = [d for d in ds if d > D]
        delta = sum((terms[d] for d in tail), Fraction(0))
        cap = Fraction(m, phi*(D+1))
        assert 0 <= delta <= len(tail)*cap <= len(ds)*cap, (m,D)
        checks += 1
print(f'{len(moduli)} modules; {cross_checks} inégalités de totient exactes; {checks} bornes de queue exactes : succès.')
