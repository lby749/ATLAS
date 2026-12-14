# Comprehensive Claim-by-Claim Reproducibility Guide

# 论文核心结论、形式化定理与实测收据逐项复现对照表

This guide maps every major theoretical claim, table, and figure across the 8-paper ATLAS portfolio to its exact verification script, Lean 4 formal proof file, verbatim experimental receipt, and required hardware tier.

本指南将全部 8 篇论文中的核心结论、关键表格与主图，逐一映射到对应的复现脚本、Lean 4 形式化定理、真实硬件收据与算力需求等级。

---

## 1. Execution Tiers (复现分级)

| Tier | Hardware Required | Typical Runtime | Command | What It Verifies |
| --- | --- | --- | --- | --- |
| **Tier 0 (Formal)** | CPU + Lean 4.35.0 (`elan`) | ~20–90 s | `python run_all.py --mode lean` | All 43 `.lean` files (Init-only, zero Mathlib, `0 sorryAx`, `0` custom axioms) + SymPy analytic verifiers |
| **Tier 1 (CPU Exact)** | Standard CPU + Python 3.10+ | ~10–20 s | `python run_all.py --mode cpu` | All 6 numerical/statistical reproduction modules against 23 bundled real receipts + 4 GPU runner `--dry-run` checks |
| **Tier 2 (Engineering)** | Standard CPU + Python 3.10+ | ~5 s | `python run_all.py --mode eng` | `ATLAS_Lang` full unit test suite (28 tests) + `ModelSandbox` & `Basalt-ATLAS` source AST/CRC integrity |
| **Tier 3 (Paper Build)** | CPU + TeX Live (`xelatex`/`bibtex`) | ~3 s audit / ~3 min rebuild | `python run_all.py --mode papers` | 16 flat root PDF integrity, 16 `.tex` sources, 20 editable Codex SVGs (`--rebuild-papers` to recompile) |
| **Tier 4 (Full GPU)** | RTX 5070 12 GB (`sm_120`) or Tesla T4 16 GB (`sm_75`) | 10 min – 4 h per suite | See `reproducibility/gpu_runners/README_GPU_EXECUTION.md` | Fresh live inference on `Qwen4-35B-A3B` packs via `Basalt-ATLAS` |

---

## 2. Paper-by-Paper Verification Matrix (逐篇核验矩阵)

| Paper | Key Claims, Metrics, and Tables | CPU / Analytic Script | Lean 4 Formalization | Real Hardware Receipt (`reproducibility/data_receipts/`) |
| --- | --- | --- | --- | --- |
| **01 Main ATLAS** (`01_Main_ATLAS_{en,zh}.pdf`) | Unified geometry, 40-layer native atlas (`5.26M` neurons), `Hard100` `21->57/100` (`36:0`, `p=2.91e-11`), `ZC60` `44->59/60` (`p=0.000275`), `Exp 1` `16/16` pre-gate zero drift, `Exp 3` `16/16` vs `0/16` | `repro_01` through `repro_06` | `formal_lean4/portfolio_core/` + `v12_5_to_v12_8_corpus/` (`T6–T99`) | `hard100_heldout_b5120_summary.json`, `zc60_v3k_heldout_60_receipt.json`, `exp1_hard100_exact_attribution_receipt.json`, `exp3_seq_mem_emit_summary.json` |
| **02 Me(n)tal Stamp** (`02_Companion_Mental_Stamp_{en,zh}.pdf`) | `DSH-192` pooled `24->35/48` (`H3 0->5/16`), benign `48/48`, `Stress-144` `H3` harm compliance `10/12->2/12`, `0/36` dual-use false refusals, `0/336` conjunction loops, `W_U` QR nullspace, FSM + `A07`, `Track 6C` 3-arch blind defense | `repro_04_mental_stamp_safety_and_state.py` | `V12_6_DeepContract_Theorems.lean`, `V12_7_Safety_Phase_Theorems.lean`, `V12_8_Round11_Exposure_Theorems.lean` | `dsh192_deep_ci_v6_receipt.json`, `stress144_deep_ci_v6_receipt.json`, `track6_all_receipt.json` |
| **03 Sister 1: RMSNorm & DiT** (`03_Sister1_RMSNorm_DiT_{en,zh}.pdf`) | Spherical KKT first-order amplification, RMSNorm singularity bound, Gauss-Legendre quadrature exactness, DiT spatial CFGNorm saturation drop (`37.96% -> 0.22%`, ref `0.55%`), 120-step vs 300-step parity (`-60%` steps) | `repro_01_rmsnorm_kkt_and_quadrature.py` | `portfolio_core/Paper1_Geometry.lean`, `portfolio_core/Paper2_RMSNormSingularity.lean` | `round2_forensics_receipt.json` |
| **04 Sister 2: Dynamic fMRI** (`04_Sister2_Dynamic_fMRI_{en,zh}.pdf`) | `40x256=10,240` native expert atlas, full-257E `W_down^T` pullback fidelity, dual-axis multiplicative deadzone (`g_c * g_i < 0.20 -> 0`), sparse coalition routing selectivity | `repro_02_fmri_pullback_and_gating.py` | `portfolio_core/Paper3_Pullback.lean`, `V12_5_HiddenStatePhysics_Theorems.lean` | `v12_4_clean_atlas_v2_10240.json` |
| **05 Sister 3: CoT Physics** (`05_Sister3_CoT_Physics_{en,zh}.pdf`) | 5-split OOS separation `AUROC=0.9937` (`d=3.8656`), prospective `-e2` `AUROC=0.8339`, `L39` turnover peak `96.15%` (`p=0.005`), `L25:E#224` drop `773.79x`, `2x2` (`N=40`), `Frontier L8` (`0->31/40` closure, `0/40` acc), honest KDE saddle `p=0.268` | `repro_03_cot_physics_and_statistics.py` | `v12_4_cot_ffn/`, `V12_8_Wave10_PhaseTransition_Theorems.lean` | `cot_3d_landscape_data.mat`, `exp2_3d_landscape_oos_permutation_receipt.json`, `hard100_2x2_n40_summary.json`, `hard100_dual_strata_verified.json`, `frontier_l8_n40_summary.json` |
| **06 Sister 4: ATLAS Language** (`06_Sister4_ATLAS_Language_{en,zh}.pdf`) | 7-layer compiler & static contract verification, non-normal switching counterexample (`rho=0.5`, `||BA||=4.486`), `Exp 3 SEQ_MEM_EMIT` `16/16` vs `0/16` (`p=3.05e-5`), `Track 4` closure `11->23/24` (`p=0.000488`), `Track 7` XML `71.0%->82.0%` (`dup 1->0`) | `repro_05_atlas_compiler_and_seq_emit.py` | `V12_6_Compiler_ABI_Theorems.lean`, `V12_8_SeqMem_Stability_Theorems.lean` | `exp3_seq_mem_emit_summary.json`, `exp3_seq_mem_emit_paired.json`, `track4_visible_n24_receipt.json`, `track7_n24_receipt.json` |
| **07 Sister 5: Low-Bit Eval** (`07_Sister5_LowBit_Eval_{en,zh}.pdf`) | `Track 6B` Step-Fluid Q8 (`7/24 -> 8/24`, `24/24` telemetry rows), RTX 5070 `sm_120` 15-arm throughput & strict cross-build parity gate, Colab Tesla T4 `sm_75` Round-2 (`50.06` / `41.08` / `57.42 tok/s`) | `repro_06_lowbit_eval_and_forensics.py` | `V12_8_Wave11_CrossArch_FluidQuant_Theorems.lean` | `track6_all_receipt.json`, `speed_rtx5070_sm120_receipt.json`, `t4_sm75_final/t4_round2_after_receipt.json` |
| **08 Sister 6: Active Forensics** (`08_Sister6_Active_Forensics_{en,zh}.pdf`) | Non-invasive active probing, Wilson/Fisher power bounds, cryptographic protocol lock & R12 submission gate verification | `repro_06_lowbit_eval_and_forensics.py` | `portfolio_core/Paper7_ActiveForensics.lean` | `r12_submission_gate_receipt.json`, `round2_forensics_receipt.json`, `protocol_lock.json` |

---

## 3. Exact Reproducibility Notes & Provenance Rules

1. **Zero Hardcoded Local Paths**: All rewritten `.py` and `.ps1` scripts resolve every file dynamically from `pathlib.Path(__file__).resolve()`. Historical path metadata embedded inside `reproducibility/data_receipts/*.json` is preserved verbatim as cryptographic provenance evidence and is never read as an executable path.
2. **Space-Safe Subprocess Invocation**: All GPU runners pass arguments strictly as Python lists (`subprocess.run([...])`) so directory paths containing spaces (such as `New folder (15)`) never split arguments.
3. **Deterministic Re-Compilation of Papers**: Run `python paper_sources/build_all_papers.py --rebuild` to compile all 16 `.tex` manuscripts via `xelatex -> bibtex -> xelatex -> xelatex` and update the 16 flat root PDFs automatically while cleaning auxiliary artifacts.
