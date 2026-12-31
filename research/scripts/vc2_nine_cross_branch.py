from itertools import combinations
A=[5886,7918,6015,6079,7135]
B=[int(x.split()[0]) for x in open('work-scratch/vc2_five_orbits.txt')]
assert len(B)==72
pairs=[]
def pattern_counts(H,coords):
 c=[0]* (1<<len(coords))
 for h in H:c[sum(((h>>v)&1)<<i for i,v in enumerate(coords))]+=1
 return c
for a in A:
 Arows=[i for i in range(16) if a>>i&1]
 for b in B:
  Brows=[i for i in range(32) if b>>i&1];total=len(Arows)*len(Brows)
  if total<=163:continue
  best=0;bestpair=None
  for ia,ib in [(2,1),(1,2)]:
   for aa in combinations(range(4),ia):
    ca=pattern_counts(Arows,aa)
    for bb in combinations(range(5),ib):
     cb=pattern_counts(Brows,bb)
     v=min(x*y for x in ca for y in cb)
     if v>best:best=v;bestpair=(aa,bb)
  pairs.append((a,b,total,best,bestpair))
failed=[v for v in pairs if v[2]-v[3]>163]
print('over capacity',len(pairs),'fixed in one cross triple',len(pairs)-len(failed),'still exceed',len(failed))
print('worst remaining',sorted(failed,key=lambda x:x[2]-x[3],reverse=True)[:6])
