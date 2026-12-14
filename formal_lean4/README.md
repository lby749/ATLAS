# Formal Verification Suite (Lean 4.35.0, 100% Init-Only)

# Lean 4.35.0 形式化验证语料与自动机检套件

## 1. Corpus Overview

This directory contains all **43 `.lean` source files** spanning the entire 8-paper ATLAS portfolio, organized cleanly into three self-contained subtrees with **zero Mathlib dependency** (`Init`-only):

| Subtree | `.lean` Files | Scope | Build / Check Method |
| --- | --- | --- | --- |
| `portfolio_core/` | 16 | Core Papers 1–7 geometric, pullback, RMSNorm, routing, and forensics proofs + `verify_symbolic_analytic.py` | `lake build` + SymPy verifier |
| `v12_4_cot_ffn/` | 4 | CoT FFN trajectory, spectral, and phase transition formalizations + SymPy verifier | `lake build` + SymPy verifier |
| `v12_5_to_v12_8_corpus/` | 23 | Late V12.5–V12.8 theorems (`T6–T99`, `122` numbered theorems, `227` declaration-level `#print axioms` checks) | Direct `lean` compile + `#print axioms` audit |
| **Total** | **43** | **622 physical / 549 byte-deduplicated declarations, `0 sorryAx`, `0` custom axioms** | `verify_all_lean4.py` |

## 2. Running Automated Verification

Requires Lean `v4.35.0` (matching `lean-toolchain`: `leanprover/lean4:v4.35.0`).

```powershell
# PowerShell
.\formal_lean4\Verify-Lean4.ps1

# Python
python formal_lean4\verify_all_lean4.py
```

The verifier compiles both Lake packages (`portfolio_core` and `v12_4_cot_ffn`), type-checks every one of the 23 standalone files in `v12_5_to_v12_8_corpus/`, runs automated `#print axioms` verification confirming zero `sorryAx` and zero custom axioms, executes bundled SymPy analytic checks, and saves a machine-readable receipt to `audit/lean4_verification_receipt.json`.
