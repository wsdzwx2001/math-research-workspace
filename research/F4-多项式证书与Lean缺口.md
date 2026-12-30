# F₄ 接触二次型：多项式证书及 Lean 缺口

题目 L-langlands-bridges-f4-contact-quadratic-splitting，2026-12-29 prepare 和 report 均开放，报备 lease 145428；停工时停止续约。以下检查为 SymPy 在整数多项式上的精确代数运算，不是 Lean 验证。

1. 将 B(d,v,e(row i)) 写成 v 各分量的线性式：对每个 i，col i 的系数恰为 sg i∈{−1,1}，所有尚未赋值的 col j（j>i）系数为零。脚本 f4/f4-triangular-check.py 验证全部 78 项。故顺序消元可在任意交换环唯一求解。
2. 对截面 s(d,x,y) 按 x,y 展开 Q，得到 Q(s)=C(d) (A(d)x²+B(d)xy+y²)，C=Q(s(d,0,1))，C 的 d9 系数为 1。A、B、C 是整数多项式，完整展开见 f4/f4-factor-polynomials.txt，除法余数为零；脚本 f4/f4-symbolic-factor.py。由此 C=0 时 Q(s)=0。
3. 截面无条件湮灭十二个主元极化行；把 d9 替换为 −C|d9=0 后，其余两行也恒为零，脚本 f4/f4-radical-check.py。因 C=d9+C|d9=0，该替换在任意交换环等价于 C=0。
4. Q 各项权 12，截面各坐标权为题列 vw，脚本 f4/f4-weight-check.py。故 C 权 4、截面权 1 和 4 的缩放恒等式成立。
5. 对任意 v，v−s(d,v0,v3) 的第 0、3 坐标为零，而截面在其余十二个坐标上的极化均为零，所以两部分交叉项为零，得 Q 分裂。C=0 时截面在所有行上的极化为零，故全根基正是截面像；线性性给出加法与负号封闭，中心坐标不影响根基。

关键待办：将上述整数多项式证书全部转成 Lean 内核可检查的 `ring` / 三角归纳证明，并证明 foldl 的坐标求解、唯一性、所有陈述及群封闭；当前没有完整 Lean 代码，不可提交。
