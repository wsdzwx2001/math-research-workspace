import sympy as S
d=S.symbols('d0:12'); v=S.symbols('v0:14');x,y=S.symbols('x y')
def Q(v,d):
 return v[0]*(-d[11]*v[5]+d[10]*v[7]-d[8]*v[9]-d[9]*v[10]+d[7]*v[11]-d[5]*v[12]+d[0]*v[13])+v[1]*(-d[11]*v[3]+d[10]*v[6]-d[9]*v[8]+d[6]*v[9]-d[4]*v[11]-(d[0]+d[1])*v[12]-v[13])+v[2]*(d[11]*v[2]-d[10]*v[4]-d[8]*v[6]-d[6]*v[7]+d[7]*v[8]+d[3]*v[9]+d[4]*v[10]+(2*d[0]+2*d[1]+d[2])*v[11]-v[12])+v[3]*(d[8]*v[4]-d[3]*v[7]-d[5]*v[8]-(d[0]+d[1]+d[2])*v[10]+v[11])+v[4]*(d[9]*v[4]+d[6]*v[5]-d[7]*v[6]-d[4]*v[7]+(d[1]+d[2])*v[9]+v[11])+v[5]*(d[3]*v[6]+(d[0]+2*d[1]+d[2])*v[8]-v[10])+v[6]*(d[5]*v[6]-d[1]*v[7]-v[9]-v[10])+v[7]*(v[7]+v[8])
Qv=Q(v,d); col=[1,2,4,6,5,7,8,10,9,11,12,13];row=[13,12,11,9,10,8,7,5,6,4,2,1];sg=[-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
u=[0]*14;u[0]=x;u[3]=y
for c,r,k in zip(col,row,sg):
 p=S.diff(Qv,v[r]).subs(dict(zip(v,u)),simultaneous=True)
 u[c]=S.expand(-k*p)
C=S.expand(Q(u,d));print('Q_section=',S.factor(C),flush=True)
print('section coordinates:')
for i in range(14):print(i,S.factor(u[i]))
