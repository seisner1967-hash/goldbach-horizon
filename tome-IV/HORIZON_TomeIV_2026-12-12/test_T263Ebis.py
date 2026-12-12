from math import isqrt, log, log2
from decimal import Decimal, localcontext
from fractions import Fraction

# Independent sieve of smallest prime factors, no use of the rectangle for support.
N = 30000
spf = list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p] == p:
        for n in range(p*p,N+1,p):
            if spf[n] == n: spf[n] = p
proper = {}
for n in range(2,N+1):
    p=spf[n]; u=n; k=0
    while u%p==0: u//=p; k+=1
    if u==1 and k>=2: proper[n]=(p,k)
counts={'support':0,'cardinal':0,'exact_surrogate_energy':0,'decimal_log_energy':0,'four_scales':0}
with localcontext() as ctx:
    ctx.prec=50
    energies=[Decimal(0)]*(N+1)
    for n in range(1,N+1):
        energies[n]=energies[n-1]+(Decimal(proper[n][0]).ln()**2 if n in proper else 0)
    for X in range(1,1001):
        Y=3*X; r=isqrt(Y); l=Y.bit_length()-1
        seen={p**k for p in range(1,r+1) for k in range(1,l+1)}
        support={n for n in proper if n<=Y}
        for n in support:
            assert n in seen
            counts['support']+=1
        assert len(support)<=len(seen)<=r*l
        counts['cardinal']+=1
        # Exact squared weights p (rather than log p), to test the finite counting argument.
        assert sum(proper[n][0]**2 for n in support)<=r*l*Y**2
        counts['exact_surrogate_energy']+=1
        ly=Decimal(Y).ln()
        assert energies[Y]<=Decimal(r*l)*ly**2
        assert energies[Y]<=Decimal(Y).sqrt()*ly**3/Decimal(2).ln()
        counts['decimal_log_energy']+=1
        scales={X//8,X//4,X//2,X}
        assert sum(scales)<=Fraction(15,8)*X
        assert all(any(y<=x<=2*y for y in scales) for x in range(X//8,2*X+1))
        counts['four_scales']+=1
for key,val in counts.items(): print(f'{key}: {val}')
print('Total:',sum(counts.values()))
