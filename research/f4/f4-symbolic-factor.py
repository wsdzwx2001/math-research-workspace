import sympy as S, ast
src=open(str(__import__('pathlib').Path(__file__).with_name('f4-section-check.py')),encoding='utf8').read();tree=ast.parse(src); f=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='Q');exec(compile(ast.Module(body=[f],type_ignores=[]),'q','exec'))
d=S.symbols('d0:12');v=S.symbols('v0:14');x,y=S.symbols('x y');Qv=Q(v,d)
col=[1,2,4,6,5,7,8,10,9,11,12,13];row=[13,12,11,9,10,8,7,5,6,4,2,1];sg=[-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
u=[0]*14;u[0]=x;u[3]=y
for c,r,k in zip(col,row,sg):u[c]=S.expand(-k*S.diff(Qv,v[r]).subs(dict(zip(v,u)),simultaneous=True))
P=S.Poly(S.expand(Q(u,d)),x,y)
A=P.coeff_monomial(x*x);B=P.coeff_monomial(x*y);C=P.coeff_monomial(y*y)
a,ar=S.div(A,C,d[9]);b,br=S.div(B,C,d[9]);print('C monomials:',len(S.Poly(C,*d).terms()),'C d9 coeff:',S.diff(C,d[9]));print('A and B division remainders:',ar==0,br==0);print('A quotient monomials',len(S.Poly(a,*d).terms()),'B quotient monomials',len(S.Poly(b,*d).terms()));open(str(__import__('pathlib').Path(__file__).with_name('f4-factor-polynomials.txt')),'w',encoding='utf8').write('C = '+str(S.factor(C))+'\nA/C = '+str(S.expand(a))+'\nB/C = '+str(S.expand(b))+'\n')
