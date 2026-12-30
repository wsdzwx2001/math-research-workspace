import ast,sympy as S
src=open(str(__import__('pathlib').Path(__file__).with_name('f4-section-check.py')),encoding='utf8').read();f=next(n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=='Q');exec(compile(ast.Module(body=[f],type_ignores=[]),'q','exec'))
d=S.symbols('d0:12');v=S.symbols('v0:14');x,y=S.symbols('x y');q=Q(v,d)
col=[1,2,4,6,5,7,8,10,9,11,12,13];row=[13,12,11,9,10,8,7,5,6,4,2,1];sg=[-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1];dw=[1,1,1,2,2,2,3,3,4,4,5,6];vw=[1,2,3,4,4,5,5,6,6,7,7,8,9,10]
u=[0]*14;u[0]=x;u[3]=y
for c,r,k in zip(col,row,sg):u[c]=S.expand(-k*S.diff(q,v[r]).subs(dict(zip(v,u)),simultaneous=True))
def check(expr,vars,weights,target):
 return all(sum(a*b for a,b in zip(mon,weights))==target for mon,_ in S.Poly(expr,*vars).terms())
assert check(q,(*d,*v),dw+vw,12)
for i in range(14):
 assert check(u[i],(*d,x,y),dw+[1,4],vw[i]),i
print('Q weighted degree 12; all 14 section coordinates have declared weights')
