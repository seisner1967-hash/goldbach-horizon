"""Exact scalar checks only. L is an integer surrogate, not a logarithm.
No execution of Lean or proof of asymptotic statements is implied."""
from math import isqrt
from random import Random
from fractions import Fraction
from collections import Counter
rng = Random(26504)
checks = Counter()
def check(name, condition):
    assert condition, name
    checks[name] += 1

def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi-lo > 1:
        m=(hi+lo)//2
        if m**3 <= n: lo=m
        else: hi=m
    return lo

for _ in range(3000):
    L = rng.randrange(200,2000)
    J = rng.randrange(2,20)
    X = 8*L**(3*J)+rng.randrange(0,8*L**(3*J))
    T = icbrt(X)
    H = X//L**J
    V = min(H,X//200)
    Hmax = isqrt(isqrt(X))
    check('cube_floor', T**3 <= X < (T+1)**3)
    check('cube_half', T>0 and X <= 8*T**3)
    check('cube_log', T*T*L**J <= X)
    check('grid_round', H>0 and H*L**J <= X <= 2*H*L**J)
    check('diameter', V == H and 200*V <= X)
    check('fourth_floor', Hmax**4 <= X < (Hmax+1)**4)
    check('fourth_half', Hmax>0 and X <= (2*Hmax)**4)
    check('window_count', X//H+1 <= 3*L**J)
    change = 2*(H+1)+(H//(T*T)+1)*(2*X//T+1)
    check('freeze_change', change*L**J <= 38*X)

# Check scalar threshold enlargement for half-integer real exponents.
# Raising both denominators to the second power avoids irrational evaluation.
for _ in range(3000):
    l0=rng.randrange(1,500)
    L=l0+rng.randrange(0,30)
    a=rng.randrange(1,20)
    twice_A=rng.randrange(0,2*a+1)
    check('historical_denominator', l0**twice_A <= L**(2*a))

# Check one exact cutoff using a perfect fourth power, arbitrary logarithm surrogate.
for _ in range(1000):
    L=rng.randrange(2,20)
    B=rng.randrange(1,12)
    Z=rng.randrange(2,15)*L**B+rng.randrange(L**B)
    X=Z**4
    D=Z//L**B
    check('cutoff_round', D>=1 and D**4<=X and D*L**B<=Z<=2*D*L**B)
    check('cutoff_spectral', 4*D <= Z**2)

for name,n in checks.items(): print(f'{name}: {n}')
print(f'TOTAL: {sum(checks.values())}')
