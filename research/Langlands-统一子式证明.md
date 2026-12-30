# 统一子式与特殊化：完整数学证明及形式化缺口

平台题 L-langlands-bridges-common-minor-specialization；2026-12-29 官方 prepare 与报备时开放。以下是纸面证明，尚未形式化或提交。变量、假设均依平台冻结式。

记在 x₀ 处的系数矩阵为 A₀。由于 A₀u=b₀ 恰有一个解，其齐次方程零空间为零：如果 A₀h=0，唯一解 u₀ 加上 h 仍是解，因此 h=0。于是 A₀ 的行张成 (K^m)*；否则存在非零 h 被所有行湮灭。可从行族中选出 m 行构成对偶空间一组基，记行指标为 ρ:Fin m→I。m=0 时取空指标函数，空行列式为 1。令 B=(A_{ρ(i),j})，p=det B，于是 ev(x₀)(p)=det(ev(x₀)(B)) 非零，故 p≠0。

令 bρ 为选取的右端向量，并取 y=adj(B)bρ∈R^m。对任意环同态 φ:R→K 和任意满足 φ(A)u=φ(b) 的 u，选取的 m 行给出 φ(B)u=φ(bρ)。将此式左乘 adj(φ(B))，由伴随矩阵恒等式和环同态与行列式、伴随矩阵相容，得到 φ(y)=φ(p)u。此结论不需要 φ(p) 非零。

对每个指定的 ev(x)，按假设取一个解 uₓ。上式对每一行 i 给出 ev(x)((Ay)_i−p b_i)=0。共同核为零，因而 Ay=pb 在 R 的每行都成立。

令 ι:R→L 为分式域映射。由于 R 是整环且 p≠0，ι(p)≠0。把 Ay=pb 映到 L 后除以 ι(p)，得到向量 v=ι(y)/ι(p) 满足全部行。另一方面，任一满足方程的 v，应用选取 m 行及伴随矩阵恒等式，得到 ι(y)=ι(p)v，消去非零 ι(p) 即得唯一性。该论证同样适用于 m=0 和空行集。

Lean 关键缺口：从无限行族齐次核为零，利用有限维对偶生成性选出由 Fin m 编号的 m 行、并导出 Matrix.det 非零；随后展开 Matrix.adjugate_mul 与 map_det、mulVec 适配冻结式的有限和。可检查 Mathlib/LinearAlgebra/Dual/Lemmas.lean 中 FiniteDimensional.mem_span_of_iInf_ker_le_ker、LinearIndependent/Lemmas.lean 的 exists_linearIndependent，及 Matrix/NonsingularInverse.lean、Matrix/Adjugate.lean 的相应声明。不得把这份纸面证明当成已通过平台内核核验。
