from itertools import combinations
A=[5886,7918,6015,6079,7135]
B=[int(x.split()[0]) for x in open('work-scratch/vc2_five_orbits.txt')]
triples=[t for t in combinations(range(9),3) if any(i<4 for i in t) and any(i>=4 for i in t)]
def counts(H,t):
 c=[0]*8
 for h in H:c[sum(((h>>v)&1)<<i for i,v in enumerate(t))]+=1
 return c
def choose(H):
 best=-1;bestT=None
 for t in triples:
  v=min(counts(H,t))
  if v>best:best=v;bestT=t
 return bestT,best
need=[];num=0
for a in A:
 for b in B:
  H=[x|(y<<4) for x in range(16) if a>>x&1 for y in range(32) if b>>y&1]
  if len(H)<=163:continue
  t,m=choose(H)
  if len(H)-m<=163:continue
  for p in range(8):
   K=[h for h in H if sum(((h>>v)&1)<<i for i,v in enumerate(t))!=p]
   if len(K)<=163:continue
   num+=1;u,q=choose(K)
   if len(K)-q>163:need.append((a,b,len(H),t,p,len(K),u,q))
print('over-capacity first-branch cases:',num,'still exceed after optimal second cross triple:',len(need))
print('examples',need[:5])
