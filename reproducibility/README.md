# Reproducibility Suite (CPU Exact Verification + GPU Runners + Real Receipts)

# 论文可复现脚本、真实实测收据与 GPU 运行器说明

## 1. Six Modular CPU Verification Scripts

Each script runs deterministically on any standard CPU in a few seconds, recomputing statistics and theoretical equations directly from `reproducibility/data_receipts/` and saving a JSON audit report into `audit/`:

1. `repro_01_rmsnorm_kkt_and_quadrature.py`: RMSNorm KKT first-order amplification, Gauss-Legendre quadrature exactness, spherical singularity geometry, and DiT calibration checks (`Sister 1` + `Main`).
2. `repro_02_fmri_pullback_and_gating.py`: Native 40-layer x 256-expert (`10,240`) atlas audit, full-257E `W_down^T` pullback verification, and dual-axis multiplicative gating deadzone (`Sister 2` + `Main`).
3. `repro_03_cot_physics_and_statistics.py`: `Hard100` (`N=100`), `ZC60` (`N=60`), `2x2` (`N=40`), `Frontier L8` (`N=40`), `Exp 1` locked-cache exact attribution, and `Exp 2` 5-split OOS topography & permutation checks (`Sister 3` + `Main`).
4. `repro_04_mental_stamp_safety_and_state.py`: `DSH-192` & `H2-Stress-144` real sandbox audits (`336` trajectories, `0` loops), `W_U` 10-language disjunction QR nullspace projection, stateful MTD FSM + `A07` phase guard prototype, and `Track 6C` 3-architecture blind generalization (`Me(n)tal Stamp`).
5. `repro_05_atlas_compiler_and_seq_emit.py`: Live `ATLAS_Lang` compilation of all 5 `.atl` programs, non-normal switching counterexample (`rho=0.5`, `||BA||=4.486`), `Exp 3 SEQ_MEM_EMIT` (`32/32`, `16/16` vs `0/16`, `p=3.05e-5`), `Track 4`, and `Track 7` (`Sister 4`).
6. `repro_06_lowbit_eval_and_forensics.py`: `Track 6B` Step-Fluid Q8 (`N=24`), RTX 5070 `sm_120` 15-arm throughput & strict parity gate, Colab Tesla T4 `sm_75` Round-2 benchmarks, R12 submission gate, and active forensics probe simulation (`Sister 5` + `Sister 6`).

## 2. Bundled Real Experimental Receipts (`data_receipts/`)

Contains **23 verbatim JSON and MAT files** captured directly from single-card RTX 5070 (`sm_120`) and Colab High-RAM Tesla T4 (`sm_75`) runs, preserved unmodified for exact independent auditing.

## 3. Parameterized GPU Runners (`gpu_runners/`)

Four rewritten space-safe GPU runners supporting `--dry-run` (CPU preflight) and real GPU execution once `BASALT_EXE` and `QWEN4_PACK` are supplied. See `gpu_runners/README_GPU_EXECUTION.md`.
