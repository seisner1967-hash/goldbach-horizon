"""Exact scalar regression tests; no Lean or analytic estimates checked."""
from fractions import Fraction as F
from random import Random
from math import isqrt
rng=Random(26502)
counts={}
def check(name, test):
    assert test, name
    counts[name]=counts.get(name,0)+1
for _ in range(3000):
    t=rng.randint(1,100); x=rng.randint(1,8*t**3); h=rng.randint(0,x)
    g=2*(h+1)+(h//(t*t)+1)*(2*x//t+1)
    check('change_budget',g<=19*h+17*t*t+2)
for _ in range(3000):
    y=F(rng.randint(20,10000),10); d=y.numerator//y.denominator
    check('floor_half',1<=d and y/2<=d<=y<d+1)
for _ in range(2000):
    l=rng.randint(1,12); j=rng.randint(0,4); h=rng.randint(1,100); x=rng.randint(1,2*h*l**j)
    check('grid_count',x//h+1<=3*l**j)
for _ in range(2000):
    a=rng.randint(0,3); j=2*a+2+rng.randint(0,2); g=rng.randint(1,5)
    l=16*38*g+rng.randint(0,100); x=rng.randint(1,10**6)*l**j
    check('freeze_scalar',F(g*x*l*38*x,l**j)<=F(x,4*l**a)**2)
for _ in range(2000):
    z=rng.randint(2,30); x=z**4; l=rng.randint(1,12); b=rng.randint(0,4); a=rng.randint(0,3); j=rng.randint(0,4)
    g,m,u=[F(rng.randint(1,20),rng.randint(1,10)) for _ in range(3)]
    left=(3*l**j)**3*16*g*x*l*(m*x/l)**2*(u*z**3*l**(b+1))**2
    right=F(x,2*l**a)**4*6912*g*m*m*u*u*z*z*l**(4*a+2*b+1+3*j)
    check('energy_exponent',left==right)
for _ in range(1000):
    z=rng.randint(4,60); x=z**4; l=rng.randint(1,5); b=rng.randint(0,2); d=z//l**b
    if d<1 or z>2*d*l**b: continue
    c,e=rng.randint(0,10),rng.randint(1,20)
    lhs=c*z**3*l+2*d*z*z+d*d*l+3+F(e*l*x,d)
    check('spectral_scalar',lhs<=(c+7+2*e)*z**3*l**(b+1))
for _ in range(1000):
    l=rng.randint(1,4); b=rng.randint(0,2); c=rng.randint(1,3)
    # choose X as a perfect fourth power meeting the scalar premise
    z=c*c*l**(18*b)*rng.randint(1,4); x=z**4; d=z//l**b
    check('tail_rounding',c**8*l**(72*b)<=x and c**8*x**17<=(d+1)**72)
for name,n in counts.items(): print(f'{name}: {n}')
print('TOTAL:',sum(counts.values()))
