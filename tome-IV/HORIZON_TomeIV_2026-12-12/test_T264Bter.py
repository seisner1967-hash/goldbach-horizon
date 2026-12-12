"""Independent exact tests for the finite rational geometry; float regressions for kernels.
No claim of Lean checking or of numerical verification of GRH."""
from fractions import Fraction as F
from math import gcd, exp, log, pi, sin
from cmath import exp as cexp
from random import Random
from collections import Counter

cnt=Counter(); rng=Random(2643)
def pairs(D): return [(d,a) for d in range(1,D+1) for a in range(d) if gcd(d,a)==1]
def frac(p): return F(p[1],p[0])
def center(t): return t-(t+F(1,2)).__floor__()
def chk(name, ok):
    assert ok, name
    cnt[name]+=1

def mu(n):
    s=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p; s=-s
            if n%p==0: return 0
        p+=1
    return -s if n>1 else s

def weight(d): return F(mu(d),sum(gcd(a,d)==1 for a in range(d)))
for D in range(1,13):
    P=pairs(D); Q=D*D
    for s in pairs(16):
        q=s[0]
        for b in (F(0),F(1,2*D*q),-F(1,2*D*q)):
            side=[set(),set()]; total=F(0)
            for p in P:
                if p==s: continue
                t=center(b-frac(s)+frac(p)); rho=abs(t)
                chk('center_and_gap_exact', -F(1,2)<=t<F(1,2) and rho>=F(1,2*D*q))
                j=int(Q*rho); tag=int(t>=0)
                chk('bin_injection_exact',j not in side[tag]); side[tag].add(j)
                total+=1/rho
            H=sum((F(1,j) for j in range(1,Q+1)),F(0))
            chk('harmonic_bound_exact',total<=4*D*q+2*Q*H)
for q,a in pairs(60):
    s=q,(q-a)%q
    chk('resonance_pair_exact',gcd(*s)==1 and (frac((q,a))+frac(s)).denominator==1)
for _ in range(3000):
    t=rng.uniform(-.5,.5); r=rng.random(); z=cexp(2j*pi*t)
    chk('chord_float',abs(1-z)+1e-12>=4*abs(t))
    chk('kernel_float',1/abs(1-r*z)<=1/(2*abs(t))+1e-10)
    w=rng.uniform(.0001,1)*cexp(1j*rng.uniform(-pi,pi))
    chk('remainder_float',abs(cexp(-w)-1+w)<=.75*abs(w)**2+1e-12)
    chk('resonant_error_float',abs(1/(1-cexp(-w))-1/w)<=3+1e-10)
for _ in range(600):
    D=rng.randint(1,18); s=rng.choice(pairs(35)); q=s[0]
    X=rng.uniform(256,2e5); b=rng.uniform(-1,1)*min(1/(2*D*q),1/8,2/(q*X**.5))
    P=pairs(D); r=exp(-1/X); z=1/X-2j*pi*b; al=b-float(frac(s))
    val=sum(float(weight(d))/(1-r*cexp(2j*pi*(al+a/d))) for d,a in P)
    off=2*D*q+D*D*(1+log(D*D))
    pmain=float(weight(q))/z
    chk('model_truncated_profile_float',abs(val-(pmain if s in P else 0))<=off+3+1e-7)
    chk('model_full_profile_float',abs(val-pmain)<=off+3+exp(6)*(1+log(q))*X/D+1e-7)
for k,v in cnt.items(): print(k,v)
print('total',sum(cnt.values()))
