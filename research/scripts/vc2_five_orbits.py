from collections import deque,Counter
from pathlib import Path
remaining={int(x) for x in Path('work-scratch/vc2_five_maximal.txt').read_text().splitlines()}
perms=[]
for bit in range(5):perms.append([x^(1<<bit) for x in range(32)])
for bit in range(4):
 def swap(x):
  a=(x>>bit)&1;b=(x>>(bit+1))&1
  return x^((a^b)*(3<<bit))
 perms.append([swap(x) for x in range(32)])
def transform(mask,perm):
 result=0
 while mask:
  l=mask&-mask;result|=1<<perm[l.bit_length()-1];mask-=l
 return result
orbits=[]
while remaining:
 root=next(iter(remaining));remaining.remove(root);q=deque([root]);size=0;mn=root
 while q:
  x=q.popleft();size+=1;mn=min(mn,x)
  for p in perms:
   y=transform(x,p)
   if y in remaining:remaining.remove(y);q.append(y)
 orbits.append((mn,mn.bit_count(),size))
print('orbits',len(orbits),'sum',sum(z for _,_,z in orbits),'size distributions',sorted(Counter(s for _,s,_ in orbits).items()))
open('work-scratch/vc2_five_orbits.txt','w').write('\n'.join(' '.join(map(str,x)) for x in sorted(orbits)))
