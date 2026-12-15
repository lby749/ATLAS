# ATLAS 论文与实验导航

[English homepage](README.md) · [最新版双语发布页](preprints/2026-12-14/README.md)

**2026 年 12 月 14 日双语预印本** · 两篇主论文，另有七篇专题（五篇研究论文、两份技术报告）。

[主论文](#两篇主论文) · [七篇专题](#七篇专题文章) · [工程与证明总入口](#工程与证明总入口)

## 两篇主论文

### 01 · Transform Your Transformer：ATLAS

跨架构观测、内部干预与推理过程控制。

[中文版 PDF](preprints/2026-12-14/01_Transform_zh.pdf) · [英文版 PDF](preprints/2026-12-14/01_Transform_en.pdf) · [这篇的资料页](preprints/2026-12-14/README.md#paper-01)

工程与复现: [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [动态图谱与门控核验](reproducibility/repro_02_fmri_pullback_and_gating.py)  
形式化证明: [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L7-L17)

### 02 · 思想钢印

从主论文一的行为干预出发，检验语气、判断与跨情境选择。

[中文版 PDF](preprints/2026-12-14/02_Mental_Stamp_zh.pdf) · [英文版 PDF](preprints/2026-12-14/02_Mental_Stamp_en.pdf) · [这篇的资料页](preprints/2026-12-14/README.md#paper-02)

工程与复现: [行为与状态核验](reproducibility/repro_04_mental_stamp_safety_and_state.py)  
形式化证明: [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L18-L22)

## 七篇专题文章

按主题分类；编号对应最新版文件名。工程与复现链接可指向共享项目。

| 方向 | 文章与资料 | 双语全文 | 工程与复现 | 形式化证明 |
| --- | --- | --- | --- | --- |
| 理论与机制 | [03 · 小导数何时掩盖大效应？](preprints/2026-12-14/README.md#paper-03) | [中文版 PDF](preprints/2026-12-14/03_Geometry_zh.pdf) · [英文版 PDF](preprints/2026-12-14/03_Geometry_en.pdf) | [RMSNorm 与求积核验](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L23-L28) |
| 理论与机制 | [04 · 哪些神经元的作用能跨语言迁移？](preprints/2026-12-14/README.md#paper-04) | [中文版 PDF](preprints/2026-12-14/04_Mapping_zh.pdf) · [英文版 PDF](preprints/2026-12-14/04_Mapping_en.pdf) | [ModelSandbox](engineering/ModelSandbox/README.md) · [动态图谱与门控核验](reproducibility/repro_02_fmri_pullback_and_gating.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L29-L32) |
| 理论与机制 | [05 · 当思考一直变化却没有进展](preprints/2026-12-14/README.md#paper-05) | [中文版 PDF](preprints/2026-12-14/05_Thinking_zh.pdf) · [英文版 PDF](preprints/2026-12-14/05_Thinking_en.pdf) | [配对推理与 Hard100 核验](reproducibility/repro_03_cot_physics_and_statistics.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L33) |
| 应用与评测 | [06 · 算对了，为什么没交卷？](preprints/2026-12-14/README.md#paper-06) | [中文版 PDF](preprints/2026-12-14/06_Deadline_zh.pdf) · [英文版 PDF](preprints/2026-12-14/06_Deadline_en.pdf) | [配对推理与 Hard100 核验](reproducibility/repro_03_cot_physics_and_statistics.py) | 无独立 Lean 条目（见复现脚本） |
| 应用与评测 | [07 · 哪一次观测能区分竞争解释？](preprints/2026-12-14/README.md#paper-07) | [中文版 PDF](preprints/2026-12-14/07_Identification_zh.pdf) · [英文版 PDF](preprints/2026-12-14/07_Identification_en.pdf) | [精度与取证核验](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L34-L37) |
| 工程与部署 | [T1 · ATLAS：编程语言与编译器](preprints/2026-12-14/README.md#paper-t1) | [中文版 PDF](preprints/2026-12-14/T1_ATLAS_zh.pdf) · [英文版 PDF](preprints/2026-12-14/T1_ATLAS_en.pdf) | [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [编译与执行核验](reproducibility/repro_05_atlas_compiler_and_seq_emit.py) | [Lean 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L38) |
| 工程与部署 | [T2 · 模型编辑在部署后何时仍然有效？](preprints/2026-12-14/README.md#paper-t2) | [中文版 PDF](preprints/2026-12-14/T2_Precision_zh.pdf) · [英文版 PDF](preprints/2026-12-14/T2_Precision_en.pdf) | [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md) · [精度与取证核验](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [相关 Lean 结果（03.4）](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L26)；无独立条目 |

## 工程与证明总入口

[ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md)

[最新版定理与 Lean 源码索引](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md) · [仓库内 Lean 核验套件](formal_lean4/README.md) · [复现指南](REPRODUCIBILITY_GUIDE.md) · [实验数据与运行记录](reproducibility/data_receipts/)

## Acknowledgments / 致谢

| Tool / 工具 | Project contribution / 项目中的协作 |
| --- | --- |
| OpenAI Codex | Assisted with local engineering, document builds, and repository publication checks. / 协助本地工程、论文构建与仓库发布核验。 |
| Google Antigravity | Assisted with research exploration, experiment iteration, and research documentation. / 协助研究探索、实验迭代与研究记录整理。 |
| ChatGPT Dot | Assisted with cross-session coordination, manuscript introductions, and release verification. / 协助跨会话协调、论文简介整理与交付核验。 |
| DSH | Assisted with experiment execution and evidence gathering. / 协助实验执行与证据整理。 |

These are tool acknowledgments, separate from paper authorship and GitHub's automatically generated Contributors graph. / 此处记录工具协作，不计入论文署名或 GitHub 自动统计。
