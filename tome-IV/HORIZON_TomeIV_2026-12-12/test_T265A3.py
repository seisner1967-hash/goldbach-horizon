"""Exact scalar checks, not a proof of the analytic inputs or Lean compilation."""
from fractions import Fraction as F
from math import isqrt
from random import Random
from collections import Counter
rng=Random(26503)
c=Counter()
def ck(label, expr):
    assert expr, label
    c[label]+=1
# Rounded widths, including intervals shorter than the smoothing scale.
for _ in range(5000):
    Y=rng.randint(1,10**9); L=F(rng.randint(1,60),rng.randint(1,15)); L=max(F(1),L); k=rng.randrange(18)
    P=L**k; H=max(1,Y//P)
    ck('width range',1<=H<=Y)
    ck('width lower',F(Y,1)/(2*P)<=H)
    ck('width upper',H<=F(Y,1)/P+1)
# Substituted real factors obeying the inequalities from the analytic proof.
for _ in range(4000):
    r=rng.randint(1,500);Y=r*r;d=rng.randint(1,5000);k=rng.randrange(12);L=F(rng.randint(1,30));P=L**k
    H=max(1,Y//P); C=F(rng.randint(0,100),10); U=F(rng.randint(0,100),10); I=F(rng.randint(0,30),10); g=F(7,10)
    # The substitutions bound the individual logarithms, not their actual values.
    logd=L*rng.randint(0,100)/100; logY=(L-1)*rng.randint(0,100)/100
    logprodplus2=4*L*rng.randint(0,100)/100;logtwo=L*rng.randint(0,100)/100
    logl=L/6*(1+F(rng.randint(0,100),100))
    bad=logd/g*(1+logY); pp=logY*r*(logY/g)
    sharp=16*(bad+C*r*logprodplus2)*U*F(Y,H)*I+4*logtwo*(F(H,d)+2)
    row=192*U*I*(1/g+4*C)+12/g+72
    ck('row analytic scalar', (sharp+2*pp)/logl<=row*r*L**(k+1)+24*F(Y,d)/P)
# Use the historical row geometry; include composite p as a conservative superset.
for _ in range(1500):
    Z=rng.randint(1,24);X=Z**4;N=rng.randint(X,2*X);L=F(1+N.bit_length())
    P=[p for p in range(2,isqrt(N)+1) if N<p**3 and max(p,((N+2)//3-1)//p+1)<= (2*N//3)//p]
    sy=sum(N//p for p in P)
    ck('outer cardinal',len(P)<=2*Z**2)
    ck('row scale sum',sy<=2*X*L)
    # Integer upper approximations to square roots, rational to 1/1000.
    ss=sum(F(isqrt((N//p)*10**6)+1,1000) for p in P)
    ck('row root sum',ss<=2*Z**3*L)
# Pure log budgets, independent of the existence of a rounded cutoff.
for _ in range(3000):
    A=rng.randrange(10);k=A+5+rng.randrange(4);B=A+k+5+rng.randrange(4);L=F(rng.randint(1,7));D=rng.randint(1,8)
    Z=D*L**B+rng.randrange(4);X=Z**4;row=F(rng.randint(0,500),7);exp6=F(403);ld=L*rng.randint(0,100)/100
    u=2*row*Z**3*L**(k+2);v=48*X*L/L**k
    ck('log budget',u*exp6*D*ld**2+v*exp6*ld**3<=exp6*(2*row+48)*X/L**(A+1))
# Tail criteria with X=W^16, Z=W^4 and exact square-root substitution.
for _ in range(2000):
    A=rng.randrange(5);B=rng.randrange(8);L=F(rng.randint(1,5));M=F(rng.randint(0,5));K=F(rng.randint(0,5));
    W=max(1,int(48*M*K*L**(A+B))+1);Z=W**4;X=W**16
    s=max(1,isqrt(int(Z/(2*L**B)))+1);D=s*s;v=2*W
    ck('tail rounding',Z<=2*D*L**B)
    ck('tail threshold', M*X/L*(K*v/s)<=X/L**A/12)
    g=F(7,10); z=max(1,int(24/g*L**(A+2))+1);x=z*z
    ck('defect threshold',2/g*z*L**2<=x/L**A/12)
for label,n in c.items(): print(f'{label}: {n}')
print(f'TOTAL: {sum(c.values())} exact scalar checks passed')
