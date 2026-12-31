"""Check the padded fractional matching construction on cycle concepts."""
from fractions import Fraction
from itertools import combinations
from math import comb
import sys

n=int(sys.argv[1]) if len(sys.argv)>1 else 7
k=1
r=k+1
assert n>=3*k+2
H=sorted({0}|{1<<i for i in range(n)}|{(1<<i)|(1<<((i+1)%n)) for i in range(n)})
def decode(u):
    if not u:
        return 1
    i,b=next(iter(u))
    return (1<<((i-1)%n))|(1<<i) if b else (0 if i==n-1 else 1<<(i+1))

rows={h:tuple((i,(h>>i)&1) for i in range(n)) for h in H}
q={}
for h,s in rows.items():
    for t in combinations(s,r):
        q[h,t]=sum((Fraction(1,comb(n-len(U),r-len(U)))
                     for z in range(k+1) for U in combinations(t,z)
                     if decode(U)==h),Fraction())
for h in H:
    assert sum((v for (a,_),v in q.items() if a==h),Fraction())>=1
cols={t for _,t in q}
maxcol=max(sum((q.get((h,t),0) for h in H),Fraction()) for t in cols)
assert maxcol<=1
adj={h:[t for (a,t),v in q.items() if a==h and v>0] for h in H}
match={}
def augment(h,seen):
    for t in adj[h]:
        if t in seen:
            continue
        seen.add(t)
        if t not in match or augment(match[t],seen):
            match[t]=h
            return True
    return False
assert all(augment(h,set()) for h in H)
print('n=',n,'traces=',len(H),'messages=',len(cols),'max column mass=',maxcol,
      'matched=',len(match))
