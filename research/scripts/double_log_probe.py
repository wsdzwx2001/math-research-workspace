"""Exploratory finite search for M=7, k=6; no claims of exhaustive coverage."""
import itertools, random
import numpy as np
from scipy.optimize import linprog

rng = random.Random(12027)

def feasible(columns, K):
    # Each column mask indicates which of six nonperfect rows make an error.
    readable=set()
    for mask in range(1 << len(K)):
        errors=0
        for pos, col in enumerate(K):
            if mask >> pos & 1: errors |= columns[col]
        avail=(~errors)&63
        readable.add((avail & -avail).bit_length()-1 if avail else 6)
    rr=sorted(readable)
    A=np.array([[float(c >> r & 1) if r<6 else 0. for r in rr] for c in columns])
    res=linprog(np.zeros(len(rr)),A_ub=A,b_ub=np.full(len(columns),.5),A_eq=np.ones((1,len(rr))),b_eq=[1.],bounds=(0,None),method='highs')
    if res.status not in (0,2): raise RuntimeError(res.message)
    return res.success,rr

for trial in range(50):
    # Distinct private columns are necessary for hitting all six nonempty rows to require six columns.
    columns=[1<<i for i in range(6)]+rng.sample([m for m in range(1,64) if m.bit_count()>1],6)
    cols=len(columns)
    for K in itertools.combinations(range(cols),5):
        ok, rows=feasible(columns,K)
        if ok:
            print('trial',trial,'columns',columns,'easy_K',K,'readable',rows,flush=True)
            break
    else:
        print('POTENTIAL',columns,flush=True)
        break
