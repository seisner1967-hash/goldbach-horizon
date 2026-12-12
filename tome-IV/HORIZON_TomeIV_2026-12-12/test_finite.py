from fractions import Fraction as Q
from math import gcd
from itertools import accumulate
from pathlib import Path
import re

def prime(n):
    return n >= 2 and all(n % k for k in range(2, int(n**.5)+1))
allprod = twinprod = Q(1)
for p in range(1001):
    if p > 2:
        f = 1 - Q(1,(p-1)**2)
        allprod *= f
        if prime(p): twinprod *= f
        assert allprod == Q(p, 2*(p-1))
    assert twinprod >= allprod >= Q(1,2)
print('1001 indices : minoration exacte des produits partiels (rationnels).')
for m in range(1,501):
    pairs = [(d,a) for d in range(1,m+1) if m%d==0 for a in range(d) if gcd(a,d)==1]
    freq = [(m//d)*a for d,a in pairs]
    assert len(freq)==len(set(freq)) and all(0<=x<m for x in freq)
print('500 modules : injection des couples de Ramanujan.')
for f in Path('.').glob('*.lean'):
    txt=f.read_text()
    assert not re.search(r'^\s*(?:axiom\s|sorry\s*$|admit\s*$)',txt,re.M)
    assert not re.search(r'^import (?:Main|Conjectures)',txt,re.M)
print('Contrôles statiques : aucun import amont ou axiome déclaré détecté ; pas de certification Lean.')
