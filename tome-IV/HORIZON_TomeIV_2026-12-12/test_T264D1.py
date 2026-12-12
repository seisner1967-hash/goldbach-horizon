"""Independent arithmetic regression, not a Lean kernel verification."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from cmath import exp, pi
from math import isclose
rng = Random(26441)
c = Counter()
def check(tag, condition):
    assert condition, tag
    c[tag] += 1
# Exhaustive small ordinary additive energy, not energy modulo a small prime.
for mask in range(1 << 9):
    S = [n for n in range(9) if mask >> n & 1]
    C = Counter(i+j for i,j in product(S, repeat=2))
    energy = sum(x*x for x in C.values())
    check('energy_quadruples', energy == sum(i+j == k+l for i,j,k,l in product(S, repeat=4)))
    check('no_alias', energy == sum(x*x for x in Counter((i+j)%17 for i,j in product(S, repeat=2)).values()))
for _ in range(4000):
    p = [F(rng.randrange(20),rng.randrange(1,10)) for _ in range(rng.randrange(12))]
    q = [F(rng.randrange(20),rng.randrange(1,10)) for _ in p]
    check('double_cauchy', sum(a*b for a,b in zip(p,q))**4 <= sum(p)**2 * sum(a*a for a in p)*sum(b**4 for b in q))
    r,zr,zi = [F(rng.randrange(-30,31),rng.randrange(1,10)) for _ in range(3)]
    # If E = |r-Re z|, the real-part transfer is the exact triangle inequality.
    check('real_threshold', abs(r)-abs(r-zr) <= abs(zr))
    check('projection_square', (r-zr)**2 <= (r-zr)**2+zi**2)
    zs = [(rng.randrange(-9,10),rng.randrange(-9,10)) for _ in p]
    A = [z for z in zs if z[0]>=0]; B = [z for z in zs if z[0]<0]
    T = A if len(A)>=len(B) else B
    lam = min((abs(z[0]) for z in zs), default=0)
    check('sign_cardinality', 2*len(T)>=len(zs))
    check('sign_threshold', (lam*len(T))**2 <= sum(z[0] for z in T)**2+sum(z[1] for z in T)**2)
for _ in range(1000):
    X=rng.randrange(1,16); M=2*X+1; P=4*X+1
    f=[rng.randrange(-6,7) for _ in range(M)]
    B=[i for i in range(M) if rng.randrange(3)==0]
    g={i:rng.randrange(-4,5) for i in B}
    C=Counter()
    for i,j in product(range(M),B): C[i+j]+=f[i]*g[j]
    for n in range(max(B,default=0),M):
        check('ordinary_correlation', C[n] == sum(f[n-j]*g[j] for j in B))
    check('no_alias_convolution', all(n<P for n in C))
# Numerical DFT checks are reported separately.
for _ in range(120):
    X=rng.randrange(1,7); M=2*X+1; P=4*X+1
    f=[complex(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(M)]
    B=[i for i in range(M) if rng.randrange(2)]
    S=[i for i in range(M) if rng.randrange(2)]
    g={i:complex(rng.randrange(-3,4),rng.randrange(-3,4)) for i in B}
    w=[[exp(2j*pi*i*v/P) for i in range(P)] for v in range(P)]
    fs=[sum(f[i]*w[v][i] for i in range(M)) for v in range(P)]
    gs=[sum(g[i]*w[v][i] for i in B) for v in range(P)]
    ss=[sum(w[v][i] for i in S) for v in range(P)]
    C=Counter(); Q=Counter(i+j for i,j in product(S,repeat=2))
    for i,j in product(range(M),B): C[i+j]+=f[i]*g[j]
    check('float_parseval',isclose(sum(abs(z)**2 for z in fs),P*sum(abs(z)**2 for z in f),rel_tol=1e-10,abs_tol=1e-8))
    check('float_fourth_moment',isclose(sum(abs(z)**4 for z in ss),P*sum(z*z for z in Q.values()),rel_tol=1e-10,abs_tol=1e-8))
    lhs=sum(a*b*z.conjugate() for a,b,z in zip(fs,gs,ss))
    rhs=P*sum(C[i] for i in S)
    check('float_pairing',abs(lhs-rhs) < 1e-7*(1+abs(rhs)))
    bound=sum(abs(z)**2 for z in f)*sum(abs(z)**2 for z in g.values())**2*max(map(abs,fs))**2*sum(z*z for z in Q.values())
    check('float_energy_bound',abs(rhs/P)**4 <= bound+1e-7*(1+bound))
for k,v in c.items(): print(k,v)
print('exact',sum(v for k,v in c.items() if not k.startswith('float_')))
print('float',sum(v for k,v in c.items() if k.startswith('float_')))
print('total',sum(c.values()))
