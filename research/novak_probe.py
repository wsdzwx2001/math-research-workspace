import sympy as s
pr=list(s.primerange(2,1000))
hit=[]
for n in range(1,1000000,2):
 if pow(2,n,n)!=n-1: continue
 hit.append(n)
 for p in pr:
  if (pow(2,n,n*p*p)+1)%(n*p*p)==0:
   print('COUNTEREXAMPLE',n,p,flush=True); raise SystemExit
print('no counterexample',len(hit),hit[:30])
