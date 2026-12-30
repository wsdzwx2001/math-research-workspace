import ast,sympy as S
src=open(str(__import__('pathlib').Path(__file__).with_name('f4-section-check.py')),encoding='utf8').read();f=next(n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=='Q');exec(compile(ast.Module(body=[f],type_ignores=[]),'q','exec'))
d=S.symbols('d0:12');v=S.symbols('v0:14');x,y=S.symbols('x y');q=Q(v,d)
cols=[1,2,4,6,5,7,8,10,9,11,12,13];rows=[13,12,11,9,10,8,7,5,6,4,2,1];sg=[-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
u=[0]*14;u[0]=x;u[3]=y
for c,r,k in zip(cols,rows,sg): u[c]=S.expand(-k*S.diff(q,v[r]).subs(dict(zip(v,u)),simultaneous=True))
for i in rows: assert S.expand(S.diff(q,v[i]).subs(dict(zip(v,u)),simultaneous=True))==0,i
sec=S.Poly(S.expand(Q(u,d)),x,y);C=sec.coeff_monomial(y*y);d9root=-C.subs(d[9],0)
for i in [0,3]:
 b=S.expand(S.diff(q,v[i]).subs(dict(zip(v,u)),simultaneous=True));assert S.expand(b.subs(d[9],d9root))==0,i
print('section annihilates 12 pivot rows unconditionally; C=0 forces both remaining rows to zero as integral polynomial identities')
