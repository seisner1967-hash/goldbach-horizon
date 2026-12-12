"""Exact scalar regressions only, not a proof or a Lean check."""
from fractions import Fraction as F
from random import Random
from math import floor
r=Random(265)
counts={}
def ck(name, x):
    assert x, name
    counts[name]=counts.get(name,0)+1
for _ in range(3000):
    K=r.randint(2,8); b=r.randint(1,3); L=F(r.randint(1,12),r.randint(1,4))+1
    Q=F(r.randint(1,12),r.randint(1,8)); f=r.randint(0,5); Q0=max(1,Q)
    theta=K**(10*b)*(Q0*L**f)**2; h=floor(theta)+1
    ck('strict forbidden square', K**(10*b)*(Q*L**f)**2 < h)
    ck('integer length upper', 1<=h<=2*theta)
for _ in range(4000):
    L=F(r.randint(1,15),r.randint(1,5))+1; J=r.randint(0,4); h=r.randint(1,200)
    V=r.randint(1,1000); X=r.randint(1,max(1,floor(2*V*L**J)))
    M=floor(5*L**J*h)+r.randint(1,100)
    ck('diameter from large direction', h*2*X<=V*(M-1))
    ck('length from large direction', 1<M and h<=M)
for _ in range(4000):
    G=F(r.randint(1,20),r.randint(1,10)); L=F(r.randint(1,10),r.randint(1,5))+1
    E=F(r.randint(1,20),r.randint(1,10))+1; e=r.randint(0,5)
    y=G*L**e*E; K=floor(y)+2
    ck('doubling rounding lower', K>=2 and y<=K)
    ck('doubling rounding upper', K<=(G+2)*L**e*E)
for _ in range(3000):
    t=F(r.randint(1,20),r.randint(1,5))+1
    u,v,w=[F(r.randint(1,30),r.randint(1,10)) for _ in range(3)]
    C=1+u+v+w; L=C*t**5+1
    ck('growth coefficient first', u*t<L)
    ck('growth coefficient second', v*t<L)
    ck('growth coefficient fifth', w*t**5<L)
for _ in range(2000):
    # surrogate logarithms satisfying exactly the inequalities of the finite proof
    t=F(r.randint(1,20),r.randint(1,5))+1
    c0=F(r.randint(1,10),2); b=r.randint(1,5); cK=F(r.randint(1,20),2)
    L=4*(c0+1+b*cK)*t+1
    logA=(L-c0)/2-t-b*cK*t
    ck('BSG logarithmic mass lower', L/4<logA)
    cH=F(r.randint(1,20),2); L=4*(cH+c0+2)*t+1
    ck('Hmax logarithmic comparison', cH*t<(L-c0)/4-1)
for name,n in counts.items(): print(f'{name}: {n}')
print('TOTAL',sum(counts.values()))
