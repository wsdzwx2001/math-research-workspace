from itertools import combinations
from pathlib import Path
Path("work-scratch").mkdir(exist_ok=True)
from collections import Counter
triples=list(combinations(range(5),3));cube=(1<<32)-1
patterns=[[sum(1<<h for h in range(32) if sum(((h>>v)&1)<<i for i,v in enumerate(tri))==p) for p in range(8)] for tri in triples]
F={cube}
for tri,masks in zip(triples,patterns):
 G=set()
 for s in F:
  if any(not s&m for m in masks):G.add(s)
  else:G.update(s&~m for m in masks)
 F=G;print('generated',tri,len(F),flush=True)
maxi=[]
for s in F:
 excluded=cube^s; forced=0
 for masks in patterns:
  absent=[m for m in masks if not s&m]
  if len(absent)==1:forced|=absent[0]
  if excluded&~forced==0:break
 if excluded&~forced==0:maxi.append(s)
print('maximal classes',len(maxi),'size distribution',sorted(Counter(v.bit_count() for v in maxi).items()),flush=True)
open('work-scratch/vc2_five_maximal.txt','w').write('\n'.join(map(str,sorted(maxi))))
