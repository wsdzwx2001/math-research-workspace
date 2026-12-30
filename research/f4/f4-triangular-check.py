import ast,sympy as S
src=open(str(__import__('pathlib').Path(__file__).with_name('f4-section-check.py')),encoding='utf8').read();f=next(n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=='Q');exec(compile(ast.Module(body=[f],type_ignores=[]),'q','exec'))
d=S.symbols('d0:12');v=S.symbols('v0:14');q=Q(v,d)
cols=[1,2,4,6,5,7,8,10,9,11,12,13];rows=[13,12,11,9,10,8,7,5,6,4,2,1];sg=[-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
for i in range(12):
 b=S.diff(q,v[rows[i]])
 assert S.expand(S.diff(b,v[cols[i]])-sg[i])==0
 for j in range(i+1,12): assert S.diff(b,v[cols[j]])==0,(i,j)
print('all pivots ±1 and future coefficients zero: verified symbolically over Z')
