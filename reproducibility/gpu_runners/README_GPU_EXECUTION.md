# GPU True-Hardware Execution Guide (RTX 5070 sm_120 & Colab Tesla T4 sm_75)

## 1. Overview (中文 / English)

All four scripts in `reproducibility/gpu_runners/` are rewritten without hardcoded local paths and pass every argument via Python `subprocess.run([...])` list vectors, ensuring safe execution even when directory names contain spaces.

本目录 4 份 GPU 真机运行器均采用零硬编码路径与列表参数调用，支持 `--dry-run` 无卡预检与带空格目录名安全执行。

## 2. Dry-Run Verification (No GPU Required)

```powershell
python reproducibility\gpu_runners\run_gpu_exp1_locked_attribution.py --dry-run
python reproducibility\gpu_runners\run_gpu_exp3_seq_mem_emit.py --dry-run
python reproducibility\gpu_runners\run_gpu_hard100_zc60_budget_clock.py --suite hard100 --dry-run
python reproducibility\gpu_runners\run_gpu_mental_stamp_11k_blind.py --dry-run
```

## 3. Environment Variables for Real GPU Execution

Set once in PowerShell or bash before invoking any runner:

```powershell
$env:BASALT_EXE = "PATH\TO\basalt.exe"
$env:QWEN4_PACK = "PATH\TO\Qwen4-35B-A3B-NVFP4.basalt"
```

## 4. Hardware Tiers & Build Sources

| Target Hardware | Engine Source in Package | Quantized Pack Tier | Verified Throughput Receipt |
| --- | --- | --- | --- |
| NVIDIA RTX 5070 12 GB (`sm_120`, 32 GB RAM) | `engineering/Basalt-ATLAS/engine_sm120_rtx5070/` | `Qwen4-35B-A3B-NVFP4.basalt` | `data_receipts/speed_rtx5070_sm120_receipt.json` (up to `169.43 tok/s`) |
| Google Colab Tesla T4 16 GB (`sm_75`, 50 GB RAM) | `engineering/Basalt-ATLAS/engine_sm75_colab_t4/` | `UD-Q2_K_XL` / `UD-IQ4_XS` | `data_receipts/t4_sm75_final/t4_round2_after_receipt.json` (`50.06` / `41.08` / `57.42 tok/s`) |

## 5. Exact Determinism Flags (Exp 1 & Exp 3)

To guarantee `0` pre-gate token drift and bit-exact self-replay (`--spec 0`):

```text
--expert-cache 3072 --resident-budget-gib 4 --prefill-cpu-share 0 --short-read 0 --reproducible --adapt-swaps 0
```
