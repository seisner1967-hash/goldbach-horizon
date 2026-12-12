"""Exact rational regression checks. The polynomial is a C^3 surrogate,
not Mathlib's C-infinity smoothTransition. No analytic claim is certified here."""
from fractions import Fraction as F
from math import comb, factorial
from random import Random
from collections import Counter
rng = Random(264204)
counts = Counter()
def check(label, condition):
    assert condition, label
    counts[label] += 1
# degree-seven smoothstep: flat through order three at 0 and 1
coef = {4:35, 5:-84, 6:70, 7:-20}
def s(j,t):
    if t<=0: return F(0)
    if t>=1: return F(1 if j==0 else 0)
    return sum(F(c*factorial(i)//factorial(i-j))*t**(i-j) for i,c in coef.items() if i>=j)
C = max(1, *(sum(abs(c)*factorial(i)//factorial(i-j) for i,c in coef.items() if i>=j) for j in range(4)))
for k in range(4):
    check('binomial_exact', sum(comb(k,j) for j in range(k+1)) <= 8)
    for i in range(-100,201):
        check('surrogate_derivatives_exact', abs(s(k,F(i,100))) <= C)
for _ in range(2500):
    a=F(rng.randrange(0,101),100); b=F(rng.randrange(int(a*100),101),100)
    delta=F(rng.randrange(1,101),100); u=F(rng.randrange(-200,301),100)
    R=1/delta
    l=(u-a+delta)/delta; r=(b+delta-u)/delta
    v=[s(j,l)*R**j for j in range(4)]
    w=[s(j,r)*(-R)**j for j in range(4)]
    G=[sum(comb(k,j)*v[j]*w[k-j] for j in range(k+1)) for k in range(4)]
    # Derivative of exp(u) G(u), divided by exp(u), exact rational.
    E=[sum(comb(k,j)*G[j] for j in range(k+1)) for k in range(4)]
    for k in range(4):
        check('affine_left_exact', abs(v[k]) <= C*R**k)
        check('affine_right_exact', abs(w[k]) <= C*R**k)
        check('leibniz_window_exact', abs(G[k]) <= 8*C*C*R**k)
        check('leibniz_multiplier_exact', abs(E[k]) <= 64*C*C*R**k)
        if a<u<b: check('plateau_exact', E[k]==1)
        if u<a-delta or b+delta<u: check('outside_exact', E[k]==0)
        # Since exp(u) <= exp(2) on the support, divide the majorant by exp(2).
        # Bounding the normalized derivative by abs(E[k]) suffices on the support.
        rhs=(1 if a<=u<=b else 0)+64*C*C*R**k*((a-delta<=u<=a)+(b<=u<=b+delta))
        check('band_majorant_exact', abs(E[k]) <= rhs)
for _ in range(2500):
    d=F(rng.randrange(1,1001),1000); l=F(rng.randrange(0,1001),1000)
    P=F(rng.randrange(1,1000),17); Q=F(rng.randrange(0,1000),11)
    U=2*(P+2*Q); R=1/d
    J=[l*P+2*d*Q/d**k for k in range(4)]
    check('l1_order0_exact',J[0]<=P+2*Q)
    check('l1_order1_exact',J[1]<=P+2*Q)
    check('l1_order3_exact',J[3]<=(P+2*Q)*R**2)
    check('mixed_budget1_exact',J[0]+J[1]<=U)
    check('mixed_budget3_exact',J[0]+J[3]<=U*R**2)
for A in range(1,101):
    K=A+6; B=A+K+7
    check('parameters_exact', K+4-B == -A-3 and 4-K == -A-2)
    check('energy_exponent_exact', (4*A+2*(A+3*K+7)+1)-(4*A+2*B+1)==4*K)
for k,v in counts.items(): print(k,v)
print('total',sum(counts.values()))
