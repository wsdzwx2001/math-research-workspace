"""Find a deterministic one-point decoder for the cycle class or prove SAT infeasible."""
from itertools import product
import sys
from ortools.sat.python import cp_model

n=int(sys.argv[1]) if len(sys.argv)>1 else 5
full=(1<<n)-1
H={0}|{1<<i for i in range(n)}|{(1<<i)|(1<<((i+1)%n)) for i in range(n)}
keys=[None]+[(i,b) for i in range(n) for b in (0,1)]
model=cp_model.CpModel()
pick={(j,h):model.new_bool_var(f'k{j}p{h}') for j in range(len(keys)) for h in range(1<<n)}
for j in range(len(keys)):
    model.add_exactly_one(pick[j,h] for h in range(1<<n))
samples=[]
for bits in product((-1,0,1),repeat=n):
    pos=sum(1<<i for i,b in enumerate(bits) if b==1)
    neg=sum(1<<i for i,b in enumerate(bits) if b==0)
    if not any(h&pos==pos and not h&neg for h in H):
        continue
    samples.append((pos,neg))
    active=[0]+[j for j,(i,b) in enumerate(keys[1:],1) if ((pos if b else neg)>>i)&1]
    model.add_bool_or(pick[j,h] for j in active for h in range(1<<n) if h&pos==pos and not h&neg)
solver=cp_model.CpSolver()
solver.parameters.max_time_in_seconds=30
solver.parameters.num_search_workers=4
status=solver.solve(model)
print('n=',n,'samples=',len(samples),'status=',solver.status_name(status))
if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    for j,key in enumerate(keys):
        print(key, next(h for h in range(1<<n) if solver.value(pick[j,h])))
