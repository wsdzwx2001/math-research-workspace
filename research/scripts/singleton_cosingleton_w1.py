"""LP feasibility of W(1) for singleton and co-singleton concepts."""
import sys
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

n=int(sys.argv[1]) if len(sys.argv)>1 else 5
full=(1<<n)-1
H=sorted({1<<i for i in range(n)} | {full^(1<<i) for i in range(n)})
F=1<<n
keys=[None]+[(i,b) for i in range(n) for b in (0,1)]
samples=[]
for bits in product((-1,0,1),repeat=n):
    pos=sum(1<<i for i,b in enumerate(bits) if b==1)
    neg=sum(1<<i for i,b in enumerate(bits) if b==0)
    if any((h&pos)==pos and not(h&neg) for h in H):
        samples.append((pos,neg))
mat=lil_matrix((len(samples),len(keys)*F))
for row,(pos,neg) in enumerate(samples):
    active=[0]+[j for j,(i,b) in enumerate(keys[1:],1) if ((pos if b else neg)>>i)&1]
    for j in active:
        for h in range(F):
            if h&pos==pos and not(h&neg):
                mat[row,j*F+h]=-1
eq=lil_matrix((len(keys),len(keys)*F))
for j in range(len(keys)):
    eq[j,j*F:(j+1)*F]=1
sol=linprog(np.zeros(len(keys)*F),A_ub=mat.tocsr(),b_ub=-np.ones(len(samples)),
            A_eq=eq.tocsr(),b_eq=np.ones(len(keys)),bounds=(0,None),method='highs')
print('n=',n,'concepts=',len(H),'samples=',len(samples),'status=',sol.message)
if not sol.success:
    from scipy.sparse import hstack, vstack
    objective=np.zeros(len(keys)*F+1)
    objective[-1]=-1
    A=hstack([mat.tocsr(),np.ones((len(samples),1))],format='csr')
    E=hstack([eq.tocsr(),np.zeros((len(keys),1))],format='csr')
    opt=linprog(objective,A_ub=A,b_ub=np.zeros(len(samples)),A_eq=E,
                b_eq=np.ones(len(keys)),bounds=[(0,None)]*(len(keys)*F)+[(0,None)],method='highs')
    if opt.success:
        from fractions import Fraction
        print('max minimum coverage:',Fraction(float(opt.x[-1])).limit_denominator(10000))
        dual=-opt.ineqlin.marginals
        print('positive dual weights:',[(samples[i],str(Fraction(float(w)).limit_denominator(10000)))
             for i,w in enumerate(dual) if w>1e-8])
