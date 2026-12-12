"""Numerical diagnostics: integer memberships; float64 logarithms/variances."""
import math
from fractions import Fraction
import numpy as np

def sieve(n):
    spf=np.zeros(n+1,dtype=np.int64)
    for p in range(2,math.isqrt(n)+1):
        if spf[p]==0:
            v=spf[p*p::p]; v[v==0]=p
    ix=np.arange(n+1); prime=(spf==0)&(ix>=2); spf[prime]=ix[prime]
    primes=ix[prime]; theta=np.zeros(n+1); theta[primes]=np.log(primes)
    lam=theta.copy()
    for p in primes[primes<=math.isqrt(n)]:
        p=int(p); v=p*p
        while v<=n: lam[v]=math.log(p); v*=p
    return spf,prime,primes,theta,lam

def phi(q,spf):
    a=r=q
    while a>1:
        p=int(spf[a]); r-=r//p
        while a%p==0:a//=p
    return r

def variance(spf,lam):
    print('PRACHAR: X, couples, max_ratio_1+log, q, J, max_ratio_log',flush=True)
    total=0
    for X in [100,1000,10000,100000,1000000]:
        qs={1,2,3,4,5,6,7,8,10,12,16,30,60,120,210,math.isqrt(X)}
        qs|={max(1,X//(3*j)) for j in [1,2,3,5,10,30,100,300,1000]}
        best=(-1,0,0); raw=0; count=0
        xx=np.arange(X,2*X+1)
        for q in sorted(q for q in qs if q<=X//3):
            x=xx[np.gcd(xx,q)==1]; top=X//(3*q)
            js=sorted({j for j in [1,2,3,5,10,30,100,math.isqrt(top),max(1,top//2),top] if 1<=j<=top})
            s=None
            for J in js:
                if J<=16: val=sum((lam[x+q*j] for j in range(1,J+1)),np.zeros(len(x)))
                else:
                    if s is None:
                        # only use needed range; pad last row
                        v=lam[:2*X+q*top+1]; v=np.pad(v,(0,(-len(v))%q)); s=np.cumsum(v.reshape(-1,q),axis=0).ravel()
                    val=s[x+q*J]-s[x]
                err=val-q*J/phi(q,spf); v=float(np.dot(err,err))
                rat=v/(X*J*(1+math.log(X))**4); raw=max(raw,v/(X*J*math.log(X)**4))
                if rat>best[0]:best=(rat,q,J)
                count+=1
        total+=count; print(f'{X},{count},{best[0]:.10g},{best[1]},{best[2]},{raw:.10g}',flush=True)
    print('Couples testés:',total,flush=True)

def sampling():
    samples=cases=0
    for X in range(3,51):
        w=[(n*n+3*n+7)%19 for n in range(5*X+1)]
        for q in range(1,X//3+1):
            for J in sorted({1,X//(3*q)}):
                lhs=rhs=Fraction(0); center=Fraction(q*J,sum(math.gcd(a,q)==1 for a in range(q)))
                for a in range(q):
                    if math.gcd(a,q)!=1:continue
                    seen=set()
                    for x in range(X,2*X+1):
                        if x%q!=a:continue
                        p=Fraction(sum(w[x+q*j] for j in range(1,J+1)))-center; lhs+=q*p*p
                        for i in range(q):
                            y=x+i; assert y not in seen and X<=y<4*X; seen.add(y)
                            v=Fraction(sum(w[n] for n in range(y+1,y+q*J+1) if n%q==a))-center
                            assert v==p; samples+=1
                    rhs+=sum((Fraction(sum(w[n] for n in range(y+1,y+q*J+1) if n%q==a))-center)**2 for y in range(X,4*X))
                assert lhs<=rhs; cases+=1
    print('Contrôles exacts: samples',samples,'variances',cases,flush=True)

def bad(spf,prime,primes,theta):
    pp=primes[primes>2].astype(float); C2=float(np.exp(np.log1p(-1/(pp-1)**2).sum()))
    P=len(spf)-1; lo=C2*(1-1/(P-1)); hi=C2
    print(f'C2 tronquée à {P}: {C2:.12f}; intervalle de queue hors arrondis [{lo:.12f},{hi:.12f}]')
    print('X,A,badPrime,badSemi,badBoth,ambigu_tail,central_prime_zero',flush=True)
    rr=np.arange(40001); sf=spf[:40001]; second=rr//np.maximum(sf,1)
    semi=(rr>=4)&prime[sf]&prime[second]&(sf<=second)
    for X in [100,1000,5000,20000]:
        counts={A:np.zeros(4,dtype=np.int64) for A in [1,2,3]}; zeros=0
        for N in range(X+1+(X%2==0),2*X+1,2):
            r=np.arange((N+2)//3,(2*N)//3+1); m1=prime[r]; m2=semi[r]&(sf[r]**3>N)&(second[r]**3>N)
            sig=np.array([theta[N-r[m1]].sum(),theta[N-r[m2]].sum()]); mass=np.array([m1.sum(),m2.sum()]); zeros+=int(sig[0]==0)
            n=N; mult=2.
            while n>1:
                p=int(spf[n]);
                if p>2:mult*=(p-1)/(p-2)
                while n%p==0:n//=p
            rlo=sig-hi*mult*mass; rhi=sig-lo*mult*mass
            alo=np.where((rlo<=0)&(rhi>=0),0,np.minimum(np.abs(rlo),np.abs(rhi))); ahi=np.maximum(np.abs(rlo),np.abs(rhi))
            for A in counts:
                th=X/math.log(X)**A; de=alo>th; po=ahi>th
                counts[A]+=np.array([de[0],de[1],de.any(),np.any(de!=po)],dtype=np.int64)
        for A,c in counts.items():print(f'{X},{A},{c[0]},{c[1]},{c[2]},{c[3]},{zeros}',flush=True)

if __name__=='__main__':
    spf,prime,primes,theta,lam=sieve(3000000)
    variance(spf,lam); bad(spf,prime,primes,theta); sampling()
