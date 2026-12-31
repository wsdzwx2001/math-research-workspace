"""Rational check of a uniform random padded decoder on cycle concepts."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
import sys

n=int(sys.argv[1]) if len(sys.argv)>1 else 5
k,r,M=1,2,3
H={0}|{1<<i for i in range(n)}|{(1<<i)|(1<<((i+1)%n)) for i in range(n)}
def decode(U):
    if not U:return 1
    i,b=U[0]
    return ((1<<((i-1)%n))|(1<<i)) if b else (0 if i==n-1 else 1<<(i+1))
def patch(h,t):
    for i,b in t:
        h=(h|(1<<i)) if b else (h&~(1<<i))
    return h
def fits(h,s):return all(((h>>i)&1)==b for i,b in s)
C=sum(Fraction(comb(r,i),comb(M-i,r-i)) for i in range(k+1))
checked=0
worst=None
for bits in product((-1,0,1),repeat=n):
    s=tuple((i,b) for i,b in enumerate(bits) if b>=0)
    if len(s)<M or not any(fits(h,s) for h in H):continue
    score=Fraction()
    for t in combinations(s,r):
        for i in range(k+1):
            for U in combinations(t,i):
                if fits(patch(decode(U),t),s):
                    score+=Fraction(1,comb(M-i,r-i))/C
    bound=Fraction(comb(len(s)-k,r-k),comb(M-k,r-k))/C
    assert score>=bound, (s,score,bound)
    ratio=score/bound
    worst=ratio if worst is None else min(worst,ratio)
    checked+=1
print('n=',n,'realizable long samples=',checked,'C=',C,'smallest score/bound=',worst)
