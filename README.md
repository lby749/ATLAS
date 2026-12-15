# ATLAS

[简体中文首页](README.zh-CN.md) · [GitHub Release / 版本发布页](https://github.com/lby749/ATLAS/releases/tag/preprint-2026-12-14) · [Per-paper index / 逐篇资料](preprints/2026-12-14/README.md) · [Earlier eight papers / 历史八篇](preprints/legacy-eight/README.md)

**14 December 2026 handoff edition** · Two main papers and seven related articles (five studies and two technical reports).  
**2026 年 12 月 14 日交接版** · 两篇主论文、五篇研究专题和两份技术报告。

[Main papers / 两篇主论文](#two-main-papers) · [Related articles / 七篇专题](#seven-related-articles) · [Engineering & proofs / 工程与证明](#engineering-and-proofs)

## Two main papers

### 01 · Transform Your Transformer — ATLAS / ATLAS：定位与调控模型内部计算

Cross-architecture observation, interventions and reasoning control.  
跨架构观测、内部干预与推理过程控制。

[中文 PDF](preprints/2026-12-14/01_Transform_zh.pdf) · [English PDF](preprints/2026-12-14/01_Transform_en.pdf) · [Article materials / 逐篇资料](preprints/2026-12-14/README.md#paper-01)

Engineering and verification: [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Dynamic atlas and gating checks](reproducibility/repro_02_fmri_pullback_and_gating.py)  
Formal proofs: [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L7-L17)

### 02 · Me(n)tal Stamp / 思想钢印

From the first paper’s behavioral findings to tests of tone, judgment and transfer across situations.  
从主论文一的行为干预出发，检验语气、判断与跨情境选择。

[中文 PDF](preprints/2026-12-14/02_Mental_Stamp_zh.pdf) · [English PDF](preprints/2026-12-14/02_Mental_Stamp_en.pdf) · [Article materials / 逐篇资料](preprints/2026-12-14/README.md#paper-02)

Engineering and verification: [Behavior and state verification](reproducibility/repro_04_mental_stamp_safety_and_state.py)  
Formal proofs: [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L18-L22)

## Seven related articles

Grouped by topic. IDs match the current release filenames, not the earlier eight-paper numbering. Engineering and verification links may point to shared projects.

| Area / 方向 | Article / 文章 | PDF | Engineering & verification / 工程与复现 | Formal proofs / 证明 |
| --- | --- | --- | --- | --- |
| Theory / 理论与机制 | [03 · When a small derivative hides a large effect / 小导数何时掩盖大效应？](preprints/2026-12-14/README.md#paper-03) | [中文 PDF](preprints/2026-12-14/03_Geometry_zh.pdf) · [English PDF](preprints/2026-12-14/03_Geometry_en.pdf) | [RMSNorm and quadrature checks](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L23-L28) |
| Theory / 理论与机制 | [04 · Which neural units transfer across languages? / 哪些神经元的作用能跨语言迁移？](preprints/2026-12-14/README.md#paper-04) | [中文 PDF](preprints/2026-12-14/04_Mapping_zh.pdf) · [English PDF](preprints/2026-12-14/04_Mapping_en.pdf) | [ModelSandbox](engineering/ModelSandbox/README.md) · [Dynamic atlas and gating checks](reproducibility/repro_02_fmri_pullback_and_gating.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L29-L32) |
| Theory / 理论与机制 | [05 · When reasoning moves without making progress / 当思考一直变化却没有进展](preprints/2026-12-14/README.md#paper-05) | [中文 PDF](preprints/2026-12-14/05_Thinking_zh.pdf) · [English PDF](preprints/2026-12-14/05_Thinking_en.pdf) | [Paired reasoning and Hard100 checks](reproducibility/repro_03_cot_physics_and_statistics.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L33) |
| Applications / 应用与评测 | [06 · When a correct answer misses the deadline / 算对了，为什么没交卷？](preprints/2026-12-14/README.md#paper-06) | [中文 PDF](preprints/2026-12-14/06_Deadline_zh.pdf) · [English PDF](preprints/2026-12-14/06_Deadline_en.pdf) | [Paired reasoning and Hard100 checks](reproducibility/repro_03_cot_physics_and_statistics.py) | No separate Lean entry; see verification code |
| Applications / 应用与评测 | [07 · Which observation separates competing explanations? / 哪一次观测能区分竞争解释？](preprints/2026-12-14/README.md#paper-07) | [中文 PDF](preprints/2026-12-14/07_Identification_zh.pdf) · [English PDF](preprints/2026-12-14/07_Identification_en.pdf) | [Precision and forensics checks](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L34-L37) |
| Engineering / 工程与部署 | [T1 · ATLAS: language and compiler / ATLAS：编程语言与编译器](preprints/2026-12-14/README.md#paper-t1) | [中文 PDF](preprints/2026-12-14/T1_ATLAS_zh.pdf) · [English PDF](preprints/2026-12-14/T1_ATLAS_en.pdf) | [ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [Compiler and execution checks](reproducibility/repro_05_atlas_compiler_and_seq_emit.py) | [Lean proofs / 编号证明](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L38) |
| Engineering / 工程与部署 | [T2 · When does a model edit survive deployment? / 模型编辑在部署后何时仍然有效？](preprints/2026-12-14/README.md#paper-t2) | [中文 PDF](preprints/2026-12-14/T2_Precision_zh.pdf) · [English PDF](preprints/2026-12-14/T2_Precision_en.pdf) | [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md) · [Precision and forensics checks](reproducibility/repro_06_lowbit_eval_and_forensics.py) | [Related Lean result (03.4)](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md#L26); no separate entry |

## Engineering and proofs

[ATLAS_Lang](engineering/ATLAS_Lang/README.md) · [ModelSandbox](engineering/ModelSandbox/README.md) · [Basalt-ATLAS](engineering/Basalt-ATLAS/README.md)

[Current theorem-to-Lean index](https://github.com/lby749/ATLAS-Formal-Proofs/blob/c6b02867da5b1637c6000f36bd81b6697fbc396d/THEOREMS.md) · [Bundled Lean verification suite](formal_lean4/README.md) · [Reproduction guide](REPRODUCIBILITY_GUIDE.md) · [Experimental data and receipts](reproducibility/data_receipts/)

## Earlier editions and source material

[Earlier eight bilingual papers](preprints/legacy-eight/README.md)

<details>
<summary>Expand the previous paper, LaTeX, script and evidence index</summary>

## Papers and experiments

| Paper | PDF | LaTeX | Scripts | Evidence |
|---|---|---|---|---|
|01 ATLAS|[English](01_Main_ATLAS_en.pdf) · [中文](01_Main_ATLAS_zh.pdf)|[EN](paper_sources/paper_atlas_bilingual/atlas_en.tex) · [ZH](paper_sources/paper_atlas_bilingual/atlas_zh.tex)|[01](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) · [06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[Hard100 attribution](reproducibility/data_receipts/exp1_hard100_exact_attribution_receipt.json)|
|02 Me(n)tal Stamp|[English](02_Companion_Mental_Stamp_en.pdf) · [中文](02_Companion_Mental_Stamp_zh.pdf)|[EN](paper_sources/paper_mental_stamp_bilingual/mental_stamp_en.tex) · [ZH](paper_sources/paper_mental_stamp_bilingual/mental_stamp_zh.tex)|[04](reproducibility/repro_04_mental_stamp_safety_and_state.py)|[DSH-192](reproducibility/data_receipts/dsh192_deep_ci_v6_receipt.json)|
|03 RMSNorm and DiT|[English](03_Sister1_RMSNorm_DiT_en.pdf) · [中文](03_Sister1_RMSNorm_DiT_zh.pdf)|[EN](paper_sources/sister1_rmsnorm_dit_bilingual/sister1_en.tex) · [ZH](paper_sources/sister1_rmsnorm_dit_bilingual/sister1_zh.tex)|[01](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py)|[KKT report](audit/repro_01_rmsnorm_kkt_report.json)|
|04 Dynamic fMRI|[English](04_Sister2_Dynamic_fMRI_en.pdf) · [中文](04_Sister2_Dynamic_fMRI_zh.pdf)|[EN](paper_sources/sister2_dynamic_fmri_atlas_bilingual/sister2_en.tex) · [ZH](paper_sources/sister2_dynamic_fmri_atlas_bilingual/sister2_zh.tex)|[02](reproducibility/repro_02_fmri_pullback_and_gating.py)|[Expert atlas](reproducibility/data_receipts/v12_4_clean_atlas_v2_10240.json)|
|05 CoT physics|[English](05_Sister3_CoT_Physics_en.pdf) · [中文](05_Sister3_CoT_Physics_zh.pdf)|[EN](paper_sources/sister3_cot_stat_physics_bilingual/sister3_en.tex) · [ZH](paper_sources/sister3_cot_stat_physics_bilingual/sister3_zh.tex)|[03](reproducibility/repro_03_cot_physics_and_statistics.py)|[3D landscape](reproducibility/data_receipts/cot_3d_landscape_data.mat)|
|06 ATLAS language|[English](06_Sister4_ATLAS_Language_en.pdf) · [中文](06_Sister4_ATLAS_Language_zh.pdf)|[EN](paper_sources/sister4_atlas_language_forging_bilingual/sister4_en.tex) · [ZH](paper_sources/sister4_atlas_language_forging_bilingual/sister4_zh.tex)|[05](reproducibility/repro_05_atlas_compiler_and_seq_emit.py)|[Paired trials](reproducibility/data_receipts/exp3_seq_mem_emit_paired.json)|
|07 Low-bit evaluation|[English](07_Sister5_LowBit_Eval_en.pdf) · [中文](07_Sister5_LowBit_Eval_zh.pdf)|[EN](paper_sources/sister5_lowbit_eval_sensing_bilingual/sister5_en.tex) · [ZH](paper_sources/sister5_lowbit_eval_sensing_bilingual/sister5_zh.tex)|[06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[RTX 5070 timing](reproducibility/data_receipts/speed_rtx5070_sm120_receipt.json)|
|08 Active forensics|[English](08_Sister6_Active_Forensics_en.pdf) · [中文](08_Sister6_Active_Forensics_zh.pdf)|[EN](paper_sources/sister6_active_forensics_sensing_bilingual/sister6_en.tex) · [ZH](paper_sources/sister6_active_forensics_sensing_bilingual/sister6_zh.tex)|[06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[Round 2](reproducibility/data_receipts/round2_forensics_receipt.json)|

## Engineering projects

- [ATLAS_Lang](engineering/ATLAS_Lang/) compiles steering programs and checks constraints before inference.
- [ModelSandbox](engineering/ModelSandbox/) visualizes activations and expert routing.
- [Basalt-ATLAS](engineering/Basalt-ATLAS/) contains the RTX 5070 and T4 inference engines.

## Reproduction

Start with the [experiment guide](reproducibility/README.md) and the [hardware requirements](REPRODUCIBILITY_GUIDE.md). The [release runner](run_all.py) coordinates checks. The [checksum manifest](audit/SHA256_MANIFEST.json) covers selected release files. See the [figure generators](paper_sources/figure_generators/) for plotting code.

</details>

## Acknowledgments / 致谢

| Tool / 工具 | Project contribution / 项目中的协作 |
| --- | --- |
| OpenAI Codex | Assisted with local engineering, document builds, and repository publication checks. / 协助本地工程、论文构建与仓库发布核验。 |
| Google Antigravity | Assisted with research exploration, experiment iteration, and research documentation. / 协助研究探索、实验迭代与研究记录整理。 |
| ChatGPT Dot | Assisted with cross-session coordination, manuscript introductions, and release verification. / 协助跨会话协调、论文简介整理与交付核验。 |
| DSH | Assisted with experiment execution and evidence gathering. / 协助实验执行与证据整理。 |

These are tool acknowledgments, separate from paper authorship and GitHub's automatically generated Contributors graph. / 此处记录工具协作，不计入论文署名或 GitHub 自动统计。
