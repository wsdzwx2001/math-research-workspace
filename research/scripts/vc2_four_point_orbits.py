from itertools import combinations,permutations
E=[]
for tri in combinations(range(4),3):
 for p in range(8):
  E.append(sum(1<<h for h in range(16) if sum(((h>>v)&1)<<i for i,v in enumerate(tri))==p))
def valid(x): return all(any(x&E[8*i+j]==0 for j in range(8)) for i in range(4))
maxi={h for h in range(1<<16) if valid(h) and all(not valid(h|1<<i) for i in range(16) if not h>>i&1)}
print('maximal count',len(maxi))
def transform(H,perm,flip):
 R=0
 for h in range(16):
  if H>>h&1:
   u=sum(((h>>perm[i])&1)<<i for i in range(4))^flip
   R|=1<<u
 return R
orbits=[]
while maxi:
 h=min(maxi); orbit={transform(h,p,f) for p in permutations(range(4)) for f in range(16)}
 orbits.append((h,h.bit_count(),len(orbit)));maxi-=orbit
print('orbits',sorted(orbits,key=lambda x:(x[1],x[0])))
