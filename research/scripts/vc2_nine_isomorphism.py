import sys,time,random,collections
sys.path.insert(0,r'work-scratch\igraph-deps')
import igraph as ig
leaves=[int(x,16) for x in open('work-scratch/vc2_nine_leaves.txt')]
def canon(mask):
 rows=[]
 while mask:
  t=mask&-mask;rows.append(t.bit_length()-1);mask-=t
 edges=[(2*i,2*i+1) for i in range(9)]
 for j,h in enumerate(rows):
  edges.extend((2*i+((h>>i)&1),18+j) for i in range(9))
 g=ig.Graph(n=18+len(rows),edges=edges);g.vs['c']=[0]*18+[1]*len(rows)
 p=g.canonical_permutation(color=g.vs['c']);z=g.permute_vertices(p)
 return (tuple(z.vs['c']),tuple(sorted((min(a,b),max(a,b)) for a,b in z.get_edgelist())))
def trans(mask,perm,flip):
 o=0
 while mask:
  t=mask&-mask;h=t.bit_length()-1;mask-=t
  z=sum(((h>>perm[i])&1)<<i for i in range(9))^flip;o|=1<<z
 return o
random.seed(1)
for m in random.sample(leaves,5):
 perm=list(range(9));random.shuffle(perm);flip=random.randrange(512)
 assert canon(m)==canon(trans(m,perm,flip))
print('canonical invariance checked on five signed permutations',flush=True)
t=time.monotonic();groups={}
for i,m in enumerate(leaves):
 key=canon(m)
 groups.setdefault(key,[]).append(m)
 if (i+1)%250==0: print('processed',i+1,'orbits',len(groups),'sec',round(time.monotonic()-t,1),flush=True)
print('final orbits',len(groups),'size distribution',sorted(collections.Counter(len(v) for v in groups.values()).items()),flush=True)
open('work-scratch/vc2_nine_canonical_reps.txt','w').write('\n'.join(hex(min(v)) for v in groups.values()))
