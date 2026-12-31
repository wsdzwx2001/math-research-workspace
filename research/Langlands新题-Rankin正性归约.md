# Langlands 新题：Rankin 局部正性归约

2026-12-31。`L-langlands-global-automorphic-trace-endoscopy-rankin-selberg` 本轮 prepare 为 open。冻结命题是五项全称结论的合取，包括有限 Fourier/Poisson、Rankin 局部系数正性、对数导数正性、直和迹与算术递推；仅证明其中一项不足以提交。

状态更新：该题及同批 `geometric-satake-and-six-functors`、`lafforgue-excursion-drinfeld-weights-chebotarev` 均已由他人证明。平台显示受信入口 `Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg`；入口分别引用 `LFInfra.TateFourier.Poisson.inversion`/`finite`、`LanglandsAutomorphic.GL2Global.Local.dirichlet_nonneg`/`log_derivative_nonneg`、`LanglandsAutomorphic.TraceMaassSelberg.trace_coordinates` 与 `LFInfra.CurveHN.DivisorModel.recurrence`。这些是可供其他仍开放任务核对条件后复用的已验收结果，不是本账号成果。

取复数 a,b，并令 h_j(a,b)=Σ_{t=0}^j a^t b^{j−t}。二变量 Cauchy 恒等式给出对全部 n≥0：

```
[Tⁿ] ∏_{u∈{a,b}, v∈{ā,b̄}} (1−uvT)⁻¹
 = Σ_{j=0}^{⌊n/2⌋} |(ab)^j h_{n−2j}(a,b)|².
```

故每个系数是非负实数。证明方式：先展开并证明 Σ_{r≥0} h_r(a,b)h_r(c,d)T^r=(1−abcd T²)/((1−acT)(1−adT)(1−bcT)(1−bdT))，再令 c=ā、d=b̄ 并乘 (1−abcd T²)⁻¹。此表达不除以 a−b 或 ā−b̄，因而也覆盖重根。用 SymPy 把四个符号视为独立变量核对了 n=0,…,8 的多项式恒等式；有限核对不代替一般证明。

另一项对数导数正性直接来自 Σᵢⱼ(aᵢ conj(aⱼ))^m=|Σᵢ aᵢ^m|²，加上 q>1 蕴含 log q>0。有限 Fourier 部分可检索 Mathlib `Analysis/Fourier/FiniteAbelian/Orthogonality.lean` 和 `PontryaginDuality.lean`；需要核对与任务给定加法特征标同构的精确签名。其余组分及 Lean 桥接尚未完成，本轮未提交或 Lean 核验。
