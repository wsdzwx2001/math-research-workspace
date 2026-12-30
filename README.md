# 数学研究工作区

跨设备保存证明、研究进度和平台协作说明的公开仓库。先读 [交班](交班.md)。

- `proofs/accepted/`：平台主线上的已验收定理源码。大部分副本与本地提交逐字节一致（忽略换行）；Collatz 0134、0160–0164、0167–0169、0172 的平台主线版本与本地稿不同，不能据此认定主线版本出自本账号。
- `proofs/local-copies-unconfirmed/`：上述不同的本地稿；与公开主线不同，保留作工作材料，不能因账号汇总自动断定具体文件获得验收。
- `proofs/kernel-checked-superseded/`：四份 Matmul 稿的官方编译和 Leck 内核重放通过，但任务被更早完成的证明取代；不能把锁定分视为实际入账。
- `proofs/drafts/`：本地研究稿，可能不完整或未经最终核验，不代表平台通过。
- `research/`：纸面证明、数学推导及剩余缺口，不能直接等同 Lean 内核验证。
- `proofs/account-results-2026-12-26.csv`：账号历史快照，展示入账与挂牌分，非实时。

## 安装与验证

此仓库存放精选成果，不是独立的完整 Lean 工程。多数文件依赖 Goldbach 证明库和其 Mathlib；请按 [Goldbach 参与指南](https://www.goldbach.tech/join-zh.txt) 和 [官方 CLI](https://github.com/Goldbach-Proofs/goldbach-proofs-cli) 在各设备另行安装，并在该项目锁定版本下重放。旧环境记录是 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；平台可能升级，以任务冻结环境和当前官方文档为准。请保留原库作者、许可及依赖，勿把本仓库副本冒充独立成果。

本仓库不存授权信息、平台私有回执、数据缓存、编译产物或大规模筛查快照。仓库中的草稿和纸面研究按其实际状态标注；新增内容前应核对平台规定、隐私和作者许可。
