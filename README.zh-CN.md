# ATLAS 论文与实验导航

[English homepage](README.md) · [最新版双语发布页](preprints/2026-12-14/README.md) · [历史八篇](preprints/legacy-eight/README.md)

**2026 年 12 月 14 日交接版** · 两篇主论文，另有七篇专题（五篇研究论文、两份技术报告）。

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

按主题分类；编号对应最新版文件名，不沿用旧八篇编号。工程与复现链接可指向共享项目。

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

## 历史版本与原始材料

[历史八篇双语 PDF](preprints/legacy-eight/README.md)

<details>
<summary>展开旧版论文、LaTeX、脚本及证据索引</summary>

|论文|全文|源稿|复现脚本|代表数据或报告|
|---|---|---|---|---|
|01 ATLAS总论|[中](01_Main_ATLAS_zh.pdf) · [英](01_Main_ATLAS_en.pdf)|[LaTeX](paper_sources/paper_atlas_bilingual)|[01](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py) · [06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[exp1](reproducibility/data_receipts/exp1_hard100_exact_attribution_receipt.json)|
|02 心智印记|[中](02_Companion_Mental_Stamp_zh.pdf) · [英](02_Companion_Mental_Stamp_en.pdf)|[LaTeX](paper_sources/paper_mental_stamp_bilingual)|[04](reproducibility/repro_04_mental_stamp_safety_and_state.py)|[dsh192](reproducibility/data_receipts/dsh192_deep_ci_v6_receipt.json)|
|03 RMSNorm与扩散模型|[中](03_Sister1_RMSNorm_DiT_zh.pdf) · [英](03_Sister1_RMSNorm_DiT_en.pdf)|[LaTeX](paper_sources/sister1_rmsnorm_dit_bilingual)|[01](reproducibility/repro_01_rmsnorm_kkt_and_quadrature.py)|[repro](audit/repro_01_rmsnorm_kkt_report.json)|
|04 动态fMRI|[中](04_Sister2_Dynamic_fMRI_zh.pdf) · [英](04_Sister2_Dynamic_fMRI_en.pdf)|[LaTeX](paper_sources/sister2_dynamic_fmri_atlas_bilingual)|[02](reproducibility/repro_02_fmri_pullback_and_gating.py)|[v12](reproducibility/data_receipts/v12_4_clean_atlas_v2_10240.json)|
|05 思维链统计物理|[中](05_Sister3_CoT_Physics_zh.pdf) · [英](05_Sister3_CoT_Physics_en.pdf)|[LaTeX](paper_sources/sister3_cot_stat_physics_bilingual)|[03](reproducibility/repro_03_cot_physics_and_statistics.py)|[cot](reproducibility/data_receipts/cot_3d_landscape_data.mat)|
|06 ATLAS语言|[中](06_Sister4_ATLAS_Language_zh.pdf) · [英](06_Sister4_ATLAS_Language_en.pdf)|[LaTeX](paper_sources/sister4_atlas_language_forging_bilingual)|[05](reproducibility/repro_05_atlas_compiler_and_seq_emit.py)|[exp3](reproducibility/data_receipts/exp3_seq_mem_emit_paired.json)|
|07 低比特评估|[中](07_Sister5_LowBit_Eval_zh.pdf) · [英](07_Sister5_LowBit_Eval_en.pdf)|[LaTeX](paper_sources/sister5_lowbit_eval_sensing_bilingual)|[06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[speed](reproducibility/data_receipts/speed_rtx5070_sm120_receipt.json)|
|08 主动行为取证|[中](08_Sister6_Active_Forensics_zh.pdf) · [英](08_Sister6_Active_Forensics_en.pdf)|[LaTeX](paper_sources/sister6_active_forensics_sensing_bilingual)|[06](reproducibility/repro_06_lowbit_eval_and_forensics.py)|[round2](reproducibility/data_receipts/round2_forensics_receipt.json)|

## 工程源码

- [**ATLAS_Lang**](engineering/ATLAS_Lang/) · 编译与静态检查
- [**ModelSandbox**](engineering/ModelSandbox/) · 神经元与专家激活可视化
- [**Basalt-ATLAS**](engineering/Basalt-ATLAS/) · GPU 推理与精度验证

---

# ATLAS: Complete 8-Paper Bilingual Release, Formal Proof, Reproducibility, and Engineering Package

# ATLAS 八篇双语论文、形式化证明、可复现脚本与工程源码总交付包

> **Title**: *Transform Your Transformer: A Training-Free Language Architecture for Steering (ATLAS)* — together with the companion monograph *Me(n)tal Stamp* and six vertical sister papers (`Sister 1` through `Sister 6`).
>
> **总览**：本目录平铺收录全套 8 篇中英双语论文（共 16 份终版 PDF 直接置于根目录，无嵌套目录）、完整 Lean 4.35.0 形式化验证语料（43 份无 Mathlib 依赖的 `.lean` 源码）、零硬编码路径的可复现脚本与真实硬件实测收据、以及三套完整开源工程项目源码（`ATLAS_Lang`、`ModelSandbox`、`Basalt-ATLAS`）。

---

## 1. Flat Root Paper Portfolio (16 Authoritative Bilingual PDFs)

All 16 publication-ready bilingual PDFs reside directly at the root of this folder (zero nested paper folders):

| # | Role | English PDF (Pages) | Chinese PDF (Pages) | Core Topic |
| --- | --- | --- | --- | --- |
| 01 | Main Paper | `01_Main_ATLAS_en.pdf` (23p) | `01_Main_ATLAS_zh.pdf` (21p) | Unified geometry, routing, timing, and white-box programming architecture (`ATLAS`) |
| 02 | Companion Monograph | `02_Companion_Mental_Stamp_en.pdf` (15p) | `02_Companion_Mental_Stamp_zh.pdf` (13p) | *Me(n)tal Stamp*: behavioral, cognitive, and plugin-blind safety imprinting |
| 03 | Sister Paper 1 | `03_Sister1_RMSNorm_DiT_en.pdf` (11p) | `03_Sister1_RMSNorm_DiT_zh.pdf` (11p) | RMSNorm singularity, spatial CFGNorm shield, and few-step DiT calibration |
| 04 | Sister Paper 2 | `04_Sister2_Dynamic_fMRI_en.pdf` (10p) | `04_Sister2_Dynamic_fMRI_zh.pdf` (10p) | Dynamic fMRI native 40-layer brain atlas (`5,263,360` neurons / `10,240` experts) |
| 05 | Sister Paper 3 | `05_Sister3_CoT_Physics_en.pdf` (11p) | `05_Sister3_CoT_Physics_zh.pdf` (10p) | Chain-of-thought statistical physics, 3D topography, and scale-invariant budget clock |
| 06 | Sister Paper 4 | `06_Sister4_ATLAS_Language_en.pdf` (10p) | `06_Sister4_ATLAS_Language_zh.pdf` (9p) | Seven-layer ATLAS language, ISA-v4 ABI, dormant forging, and `SEQ_MEM_EMIT` |
| 07 | Sister Paper 5 | `07_Sister5_LowBit_Eval_en.pdf` (11p) | `07_Sister5_LowBit_Eval_zh.pdf` (10p) | Low-bit evaluation, Step-Fluid Q8 dynamic precision, and dual-GPU inference |
| 08 | Sister Paper 6 | `08_Sister6_Active_Forensics_en.pdf` (12p) | `08_Sister6_Active_Forensics_zh.pdf` (11p) | Active behavioral forensics, non-invasive state sensing, and statistical auditing |

---

## 2. Directory Structure (5 Flat Supporting Directories)

```text
.
├── 01_Main_ATLAS_{en,zh}.pdf ... 08_Sister6_Active_Forensics_{en,zh}.pdf   # 16 flat bilingual PDFs
├── run_all.py                      # Master one-click verification orchestrator (Python)
├── Run-All.ps1                     # Master one-click verification entry (Windows PowerShell)
├── requirements.txt                # Minimal Python dependencies for CPU verification
├── README.md                       # This bilingual overview
├── REPRODUCIBILITY_GUIDE.md        # Claim-by-claim audit table (Paper -> Script -> Lean -> Receipt)
├── formal_lean4/                   # All 43 Lean 4.35.0 Init-only files + automated verifier
├── reproducibility/                # 6 CPU verification scripts + 23 real receipts + 4 GPU runners
├── engineering/                    # Clean source trees: ATLAS_Lang, ModelSandbox, Basalt-ATLAS
├── paper_sources/                  # Clean TeX/STY/BIB sources, 20 editable Codex SVGs, rebuilder
└── audit/                          # Live verification JSON reports and SHA-256 manifest
```

---

## 3. One-Click Quickstart (一键复现与全量核验)

### Windows PowerShell

```powershell
# Full verification (Lean 4.35.0 + all 6 CPU scripts + 4 GPU dry-runs + engineering tests + 16-PDF audit + SHA-256)
.\Run-All.ps1 -Mode all

# CPU-only fast verification (no Lean or GPU needed, completes in seconds)
.\Run-All.ps1 -Mode cpu

# Formal verification only (requires Lean 4.35.0 via elan)
.\Run-All.ps1 -Mode lean
```

### Cross-Platform Python

```bash
pip install -r requirements.txt
python run_all.py --mode all
```

All live verification receipts are written into `audit/`:
- `audit/MASTER_VERIFICATION_REPORT.json`: consolidated pass/fail status across all stages
- `audit/lean4_verification_receipt.json`: live Lean 4.35.0 compile and `#print axioms` audit for all 43 `.lean` files
- `audit/repro_01..06_*_report.json`: deterministic numerical and statistical recomputation receipts
- `audit/paper_portfolio_audit.json`: integrity check on all 16 flat PDFs, 16 `.tex` sources, and 20 editable SVGs
- `audit/SHA256_MANIFEST.json`: cryptographic digest inventory

---

## 4. Engineering Projects Included (`engineering/`)

1. **`engineering/ATLAS_Lang/`**: Seven-layer declarative white-box steering language (`ATLAS v1.1`), parser, static contract validator, ISA-v4 compiler, `wb_isa_v4_abi.h`, 5 worked `.atl` programs, and 28 unit tests.
2. **`engineering/ModelSandbox/`**: Interactive 3D voxel neuron and MoE expert explorer (`apps/`, `desktop/`, `inspect_worker.py`, `compression_worker.py`) used to inspect `Qwen4-35B-A3B` activation topography.
3. **`engineering/Basalt-ATLAS/`**: Dual-architecture C++/CUDA white-box execution engine sources:
   - `engine_sm120_rtx5070/`: RTX 5070 (`sm_120`) source with native `cvec.cu` (`flags & 4/8/16`), Step-Fluid Q8, DFlash2 speculative decoding, and `rtx5070_sm120_round11_nvfp4_int8_down_kit.zip`
   - `engine_sm75_colab_t4/`: Colab Tesla T4 (`sm_75`) unified Round-2 engine source and `bench_t4_sm75_roofline_and_parity.cu`
   - `basalt_v12_7_openai_server.py`: OpenAI-compatible runtime bridge with white-box patch flags

---

## 5. Honest Reporting & Boundary Statement

- Every headline number verified by `reproducibility/repro_01..06_*.py` is recomputed directly from the verbatim real-hardware JSON/MAT receipts bundled in `reproducibility/data_receipts/`.
- Negative results and honest boundaries are explicitly preserved in both the papers and the scripts:
  - `Frontier L8` (`N=40`): natural closure rises from `0/40` to `31/40` (`p = 9.31e-10`), while strict accuracy remains `0/40`.
  - Equal-weight out-of-sample 2D KDE saddle height in `Exp 2` yields `p = 0.268` and is treated strictly as a visual topography rather than a primary predictive test.
  - RTX 5070 `stream_both` (`169.43 tok/s`) retains strict cross-build parity gate status `all_exact_and_text = False` (FP16 `DOWN` drift resolved separately in the R11 MSVC bit-exact kit).
  - `Track 6B` Step-Fluid Q8 (`7/24 -> 8/24`, `p = 1.0`) and `Track 7` (`11/24 -> 9/24`, XML validity `71.0% -> 82.0%`, duplicate envelopes `1 -> 0`) report exact paired statistics without overstating significance.

</details>

## Acknowledgments / 致谢

| Tool / 工具 | Project contribution / 项目中的协作 |
| --- | --- |
| OpenAI Codex | Assisted with local engineering, document builds, and repository publication checks. / 协助本地工程、论文构建与仓库发布核验。 |
| Google Antigravity | Assisted with research exploration, experiment iteration, and research documentation. / 协助研究探索、实验迭代与研究记录整理。 |
| ChatGPT Dot | Assisted with cross-session coordination, manuscript introductions, and release verification. / 协助跨会话协调、论文简介整理与交付核验。 |
| DSH | Assisted with experiment execution and evidence gathering. / 协助实验执行与证据整理。 |

These are tool acknowledgments, separate from paper authorship and GitHub's automatically generated Contributors graph. / 此处记录工具协作，不计入论文署名或 GitHub 自动统计。
