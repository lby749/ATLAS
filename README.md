# ATLAS

## Latest papers · 14 December 2026

[Current bilingual preprints](preprints/2026-12-14/README.md) · [Earlier eight papers](preprints/legacy-eight/README.md) · [简体中文](README.zh-CN.md)

The current edition contains seven studies and two technical reports. The earlier papers and their reproduction materials are listed below.

[简体中文](README.zh-CN.md) · [Reproduction guide](REPRODUCIBILITY_GUIDE.md) · [Lean proofs](formal_lean4/) · [GPU experiments](reproducibility/gpu_runners/) · [Data and receipts](reproducibility/data_receipts/) · [Verification report](audit/MASTER_VERIFICATION_REPORT.json)

**Transform Your Transformer: A Training-Free Language Architecture for Steering**

Read the main paper for the architecture. The companion and six related papers cover individual experiments. Each row links both language editions to their LaTeX sources and the scripts used to check the results.

## AI-assisted contributions / AI 协作贡献

| Tool / 工具 | Project contribution / 项目中的协作 |
| --- | --- |
| OpenAI Codex | Assisted with local engineering, document builds, and repository publication checks. / 协助本地工程、论文构建与仓库发布核验。 |
| Google Antigravity | Assisted with research exploration, experiment iteration, and research documentation. / 协助研究探索、实验迭代与研究记录整理。 |
| ChatGPT Dot | Assisted with cross-session coordination, manuscript introductions, and release verification. / 协助跨会话协调、论文简介整理与交付核验。 |
| DSH | Assisted with experiment execution and evidence gathering. / 协助实验执行与证据整理。 |

These are tool acknowledgments, separate from paper authorship and GitHub's automatically generated Contributors graph. / 此处记录工具协作，不计入论文署名或 GitHub 自动统计。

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
