from itertools import combinations
from collections import Counter
A=[5886,7918,6015,6079,7135]
B=[int(x.split()[0]) for x in open('work-scratch/vc2_five_orbits.txt')]
T=[t for t in combinations(range(9),3) if any(i<4 for i in t) and any(i>=4 for i in t)]
def code(h,t):return sum(((h>>v)&1)<<i for i,v in enumerate(t))
def choose(H):
 best=-1;pick=None
 for t in T:
  c=[0]*8
  for h in H:c[code(h,t)]+=1
  v=min(c)
  if v>best:best=v;pick=t
 return pick,best
leaves=[];depths=Counter();maxdepth=0
for a in A:
 for b in B:
  H=[x|(y<<4) for x in range(16) if a>>x&1 for y in range(32) if b>>y&1]
  stack=[(H,0)]
  while stack:
   C,d=stack.pop()
   if len(C)<=163:
    leaves.append(sum(1<<h for h in C));depths[d]+=1;maxdepth=max(maxdepth,d);continue
   t,m=choose(C)
   if m==0: raise RuntimeError('no progress')
   for p in range(8):stack.append(([h for h in C if code(h,t)!=p],d+1))
print('total',len(leaves),'unique',len(set(leaves)),'depths',sorted(depths.items()),'maxdepth',maxdepth)
open('work-scratch/vc2_nine_leaves.txt','w').write('\n'.join(hex(x) for x in sorted(set(leaves))))
