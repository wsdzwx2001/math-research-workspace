from itertools import combinations,combinations_with_replacement
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
reps=[5886,7918,6015,6079,7135]
msgs=[(d,p) for d in range(256) if d.bit_count()<=2 for p in range(256) if p&~d==0]
for a,b in combinations_with_replacement(reps,2):
 H=[x|(y<<4) for x in range(16) if a>>x&1 for y in range(16) if b>>y&1]
 rows=[];cols=[]
 for i,h in enumerate(H):
  for j,(d,p) in enumerate(msgs):
   if h&d==p:rows.append(i);cols.append(j)
 G=csr_matrix(([1]*len(rows),(rows,cols)),shape=(len(H),len(msgs)))
 match=maximum_bipartite_matching(G,perm_type='column')
 print(a,b,'rows',len(H),'full-sample matching',sum(match>=0))
