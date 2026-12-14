# Engineering Projects Source Code (`ATLAS_Lang`, `ModelSandbox`, `Basalt-ATLAS`)

# 三套开源工程项目源码说明

This directory bundles clean, build-artifact-free source code for all three engineering systems behind the ATLAS portfolio:

## 1. `ATLAS_Lang/` (Seven-Layer White-Box Steering Language, `v1.1`)
- **Role**: Declarative white-box programming language, static safety/mechanism contract validator, and ISA-v4 binary emitter (`WBIS`/`WBWP`/`WBRP`/`WBRB`).
- **Contents**: `atlas_lang/` package, `wb_isa_v4_abi.h`, 5 worked `.atl` examples (`examples/01..05_*.atl`), and 28 automated unit tests (`tests/test_atlas_lang.py`, `tests/test_atlas_v11.py`).
- **Quick Test**:
  ```powershell
  python -B -X utf8 -m unittest discover -s engineering\ATLAS_Lang\tests
  ```

## 2. `ModelSandbox/` (3D Neural & MoE Expert Activation Explorer)
- **Role**: Interactive 3D voxel stack and MoE expert grid visualizer used for native dynamic fMRI inspection across 40 Transformer layers (`5,263,360` BF16 neurons).
- **Contents**: Clean source tree (`apps/`, `desktop/`, `cloud/`, `docs/`, `examples/`, `inspect_worker.py`, `compression_worker.py`, `requirements.lock.txt`) with all `.venv`, model weights, and temporary state dumps stripped.

## 3. `Basalt-ATLAS/` (Dual-Architecture C++/CUDA Inference & White-Box Execution Engine)
- **Role**: High-throughput local MoE inference engine supporting native white-box residual, weight-pullback (`WBWP`), routing-bias (`WBRP`), and stateful ISA-v4 bank (`WBRB`) execution.
- **Contents**:
  - `engine_sm120_rtx5070/`: Windows/CUDA `sm_120` (RTX 5070) full CMake/C++/CUDA/Rust source tree including `src/models/qwen4exp/kernels/cvec.cu` (`flags & 4/8/16`), Step-Fluid Q8, and DFlash2 speculative decoding.
  - `engine_sm75_colab_t4/`: Linux/CUDA `sm_75` (Colab High-RAM Tesla T4) unified Round-2 source tree and optimization notes (`t4_sm75_optimization_notes.md`).
  - `basalt_v12_7_openai_server.py`: Local OpenAI-compatible HTTP server bridge for multi-turn sandbox and agent evaluation.
  - `bench_t4_sm75_roofline_and_parity.cu`: Standalone `sm_75` CUDA roofline and numerical parity microbenchmark.
  - `wb_isa_v4_abi.h`: Shared C/C++ ABI header synchronizing `ATLAS_Lang` and `Basalt-ATLAS`.
  - `rtx5070_sm120_round11_nvfp4_int8_down_kit.zip`: Self-contained MSVC bit-exact NVFP4/INT8 `DOWN` kernel verification kit (`40,960` test cases).
