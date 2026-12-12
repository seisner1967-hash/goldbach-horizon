"""Exact rational regression checks; numerical smoke tests are labelled separately."""
from fractions import Fraction as F
from random import Random
from math import exp, sqrt, log
from collections import Counter
rng = Random(264203)
c = Counter()
for _ in range(15000):
    x = F(rng.randrange(0,10000), rng.randrange(1,100))
    R = F(rng.randrange(1,1000),rng.randrange(1,100)) + 1
    U = F(rng.randrange(0,1000),rng.randrange(1,100))
    cap = min(U/(1+x),U*R*R/(1+x**3))
    v = cap * F(rng.randrange(0,101),100)
    assert (1+x/R)**2*(1+x)*v <= 16*U
    c['mixed_scalar_exact'] += 1
    assert (1+x)*v <= 16*U/(1+x/R)**2
    c['scaled_kernel_exact'] += 1
    # exact comparison used in original cubic lemma
    assert (1+x)**3 <= 4*(1+x**3)
    c['cubic_exact'] += 1
for _ in range(10000):
    d = F(rng.randrange(1,100),100)
    U = F(rng.randrange(0,1000),100)
    M1 = U*F(rng.randrange(0,101),100)
    M3 = U/d**2*F(rng.randrange(0,101),100)
    assert M1<=U and d*d*M3<=U and M3<=U*(1/d)**2 and 1/d>=1
    c['budget_scale_exact'] += 1
    a = F(rng.randrange(0,100),100)
    b = a + (1-a)*F(rng.randrange(0,101),100)
    P = F(rng.randrange(0,101),10); Q=F(rng.randrange(0,101),10)
    for k in (0,1,3):
        # integral of a constant envelope on the three intervals
        integral = (b-a)*P + (a-(a-d))*Q/d**k + ((b+d)-b)*Q/d**k
        assert integral == (b-a)*P+2*d*(Q/d**k)
        c['band_integral_exact'] += 1
        assert integral <= P+2*Q/d**max(k-1,0)
        c['band_gain_exact'] += 1
# Actual parameter family and effect on fourth-moment exponent.
for A in range(1,101):
    K=A+6; B=A+K+7
    assert K>A+5 and B>A+K+6
    assert K+4-B < -A and 4-K < -A
    assert 4*A+2*B+1 < 4*A+2*(A+3*K+7)+1
    c['parameters_exact'] += 1
# Integral of the dilated kernel on [-T,T] has closed form.
# Exact arithmetic; limit as T grows is 2R, not claimed proven by testing.
for _ in range(2000):
    R = F(rng.randrange(1,1000),10)
    T = F(rng.randrange(0,10000),10)
    exact = 2*R*T/(R+T)
    assert 0 <= exact <= 2*R
    if T:
        assert exact < 2*R
    c['truncated_kernel_exact'] += 1
for k,v in c.items(): print(k,v)
print('total',sum(c.values()))
