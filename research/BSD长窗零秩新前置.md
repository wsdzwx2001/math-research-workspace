# BSD 长窗零秩：新验收前置与剩余缺口

2026-12-31。证明库 `origin/main` 的 `1f19ed1fb6` 含新验收的 `Conjectures.Bsd.ClosureHwCelllongZero`：对避开环境坏素数的余有限集合 S，成立 `CellLong S e.θ e.flip 0`。其导入链的 `ShortPhase.TileLift.spectral_family33` 给出环境的谱族控制。

目标 `L-bsd-port-hot-spin` 本轮 prepare 开放，要求跨度固定为 X²⁷、带标记、预算 X¹⁰/2。`CellLong ... 0` 只保证存在某个 k≥11、跨度 X^(k+3)、预算 X¹⁰；不能直接加强为固定跨度 X²⁷ 和一半预算。检查其证明链 `LongZero31`，基础 `Central` 使用 X¹⁴，因而不能把末尾存在量词直接替换为 24。

目标 `L-bsd-closure-hw-tests-provider` 本轮 prepare 开放，量词同时要求 r=0 与 r=e.r 且环境未扭转两类。新定理解决所需 `CellTests.long` 的零秩分支；正秩分支仍需正扣项的 `CellLong`，不能由零扣项单独推出。短窗和其他字段仍需与受信模块逐项组装。本次没有完整 Lean 证明或提交。

续查：`L-bsd-port-hot-spin` 随后已由他人证明，证明库 `origin/main` 的 `fb84304b06` 包含 `Conjectures.Bsd.PortHotSpin`。其 `half_center35` 将谱控制和 bank 估计直接组合到 X²⁷ 与 X¹⁰/2，补上了上段指出的两处差距；因此不应再向该已关闭题提交。`LongFromSpin32.long_rank` 仍要求独立的 `Debit`，即正扣项长窗界；新 spin 证明本身并不提供这个前提，`L-bsd-closure-hw-celllong-rank` 本轮 prepare 仍开放。
