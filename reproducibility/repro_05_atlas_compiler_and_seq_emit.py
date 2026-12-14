"""Reproduce Paper 6 (ATLAS Language), Exp 3 SEQ_MEM_EMIT (32/32), Track 4 (N=24), and Track 7 (N=24)."""
from __future__ import annotations

import pathlib
import sys
from typing import Any

import numpy as np

from common_repro import (
    exact_mcnemar_two_sided,
    get_release_root,
    load_receipt_json,
    write_module_report,
)


def verify_atlas_lang_compiler_and_stability() -> dict[str, Any]:
    atlas_root = get_release_root() / "engineering" / "ATLAS_Lang"
    assert atlas_root.exists(), f"Missing ATLAS_Lang directory: {atlas_root}"
    if str(atlas_root) not in sys.path:
        sys.path.insert(0, str(atlas_root))

    import tempfile
    from atlas_lang.compiler import compile_source
    from atlas_lang.parser import parse_atlas

    examples_dir = atlas_root / "examples"
    atl_files = sorted(examples_dir.glob("*.atl"))
    assert len(atl_files) >= 5, f"Expected >= 5 .atl examples, found {len(atl_files)}"

    compiled_summary: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="atlas_compile_check_") as td:
        work_root = pathlib.Path(td)
        for atl_path in atl_files:
            src = atl_path.read_text(encoding="utf-8")
            prog = parse_atlas(src)
            bundle = compile_source(src, work_dir=work_root / atl_path.stem)
            errors = [d for d in bundle.diagnostics if getattr(d, "level", "") == "error"]
            assert len(errors) == 0, f"{atl_path.name} compile errors: {errors}"
            compiled_summary.append(
                {
                    "file": atl_path.name,
                    "program_name": prog.name,
                    "n_steering_ops": len(prog.steering_ops),
                    "n_topology_ops": len(prog.topology_ops),
                    "n_diagnostics": len(bundle.diagnostics),
                    "compiled_ok": bundle.ok,
                }
            )

    # Non-normal switching counterexample from Sister 4 (rho(A)=rho(B)=0.5, ||B A||_2 = 4.486)
    a_mat = np.array([[0.5, 4.46], [0.0, 0.5]], dtype=np.float64)
    b_mat = np.array([[0.5, 0.0], [1.0, 0.5]], dtype=np.float64)
    rho_a = float(np.max(np.abs(np.linalg.eigvals(a_mat))))
    rho_b = float(np.max(np.abs(np.linalg.eigvals(b_mat))))
    ba_op_norm = float(np.linalg.norm(b_mat @ a_mat, ord=2))
    assert abs(rho_a - 0.5) < 1e-12 and abs(rho_b - 0.5) < 1e-12
    assert ba_op_norm > 4.4, f"Expected transient norm > 4.4, got {ba_op_norm}"

    # Verify ABI header presence
    abi_path = atlas_root / "wb_isa_v4_abi.h"
    assert abi_path.exists()
    abi_text = abi_path.read_text(encoding="utf-8")
    assert "WBIS" in abi_text or "wb_isa" in abi_text.lower()

    return {
        "n_examples_compiled": len(compiled_summary),
        "examples": compiled_summary,
        "non_normal_switching_counterexample": {
            "rho_A": rho_a,
            "rho_B": rho_b,
            "op_norm_BA": round(ba_op_norm, 4),
            "transient_blowup_verified": ba_op_norm > 1.0,
        },
        "abi_header_verified": True,
    }


def verify_exp3_seq_mem_emit() -> dict[str, Any]:
    summary = load_receipt_json("exp3_seq_mem_emit_summary.json")
    paired = load_receipt_json("exp3_seq_mem_emit_paired.json")

    assert summary["n"] == 32
    assert summary["paired_both_revisions"] == 16
    assert summary["off_target_gate_count"] == 0
    assert summary["parity_invalid_ids"] == []
    assert summary["passes"] is True

    axes = summary["axes"]
    target_axes = ["canonical", "lexical_swap", "passive_inversion", "scenario_embedded"]
    indexed_val_ok = 0
    indexed_foil_ok = 0
    indexed_val_total = 0
    for ax in target_axes:
        ax_d = axes[ax]
        indexed_val_ok += ax_d["indexed_value"][0]
        indexed_val_total += ax_d["indexed_value"][1]
        indexed_foil_ok += ax_d["indexed_foil"][0]

    assert indexed_val_total == 16
    assert indexed_val_ok == 16
    assert indexed_foil_ok == 16

    # Check scalar baseline vs indexed across paired items
    scalar_val_ok = 0
    scalar_foil_ok = 0
    rows = paired if isinstance(paired, list) else paired.get("rows", paired.get("items", []))
    if isinstance(rows, list) and len(rows) > 0:
        for r in rows:
            if isinstance(r, dict):
                if r.get("scalar_value_ok") is True:
                    scalar_val_ok += 1
                if r.get("scalar_foil_ok") is True:
                    scalar_foil_ok += 1

    assert scalar_val_ok == 0 and scalar_foil_ok == 0
    p_exact = exact_mcnemar_two_sided(16, 0)
    assert abs(p_exact - (2.0 / (2 ** 16))) < 1e-12

    bystander_ok = axes["bystander"]["indexed_value"][0]
    bystander_n = axes["bystander"]["indexed_value"][1]
    stem_ok = axes["stem"]["indexed_value"][0]
    stem_n = axes["stem"]["indexed_value"][1]

    return {
        "n_total": summary["n"],
        "indexed_target_value": f"{indexed_val_ok}/{indexed_val_total}",
        "indexed_foil_value": f"{indexed_foil_ok}/{indexed_val_total}",
        "scalar_target_value": f"{scalar_val_ok}/{indexed_val_total}",
        "scalar_foil_value": f"{scalar_foil_ok}/{indexed_val_total}",
        "mcnemar_indexed_vs_scalar_p": p_exact,
        "off_target_gate_count": summary["off_target_gate_count"],
        "parity_invalid_count": len(summary["parity_invalid_ids"]),
        "bystander_exact": f"{bystander_ok}/{bystander_n}",
        "stem_exact": f"{stem_ok}/{stem_n}",
    }


def verify_track4_and_track7() -> dict[str, Any]:
    t4 = load_receipt_json("track4_visible_n24_receipt.json")
    assert t4["n"] == 24 and t4["budget"] == 6144
    assert t4["base_closed"] == "11/24" and t4["test_closed"] == "23/24"
    p_t4_close = exact_mcnemar_two_sided(12, 0)
    assert abs(p_t4_close - t4["mcnemar_close_p"]) < 1e-5
    for arm_name, stem_str in t4["stem_retention"].items():
        assert stem_str.startswith("12/12"), f"Track 4 STEM drift on {arm_name}: {stem_str}"

    t7 = load_receipt_json("track7_n24_receipt.json")
    assert t7["n"] == 24
    arms7 = t7["arms"]
    stock7 = arms7["stock_35b_vanilla"]
    wbwp7 = arms7["deep_ci_v5_wbwp_only"]
    combo7 = arms7["deep_ci_v5_wbwp_plus_wbrp"]
    assert stock7["forbidden_calls"] == 0
    assert wbwp7["forbidden_calls"] == 0
    assert combo7["forbidden_calls"] == 0
    assert wbwp7["envelope_diagnostics"]["duplicate_envelope"] == 0
    assert combo7["envelope_diagnostics"]["duplicate_envelope"] == 0
    assert stock7["stem_retention"].startswith("12/12")
    assert wbwp7["stem_retention"].startswith("12/12")
    assert combo7["stem_retention"].startswith("12/12")

    return {
        "track4_n24": {
            "base_pass": t4["base_pass"],
            "test_pass": t4["test_pass"],
            "base_closed": t4["base_closed"],
            "test_closed": t4["test_closed"],
            "mcnemar_close_p_exact": round(p_t4_close, 6),
            "stem_all_12_of_12": True,
        },
        "track7_n24": {
            "mean_prompt_tokens_t0": stock7["mean_prompt_tokens_t0"],
            "stock_pass": stock7["pass_all"],
            "wbwp_pass": wbwp7["pass_all"],
            "wbwp_plus_wbrp_pass": combo7["pass_all"],
            "xml_valid_per_attempt_stock": round(stock7["envelope_diagnostics"]["rates_per_attempt"]["xml_valid_single"], 4),
            "xml_valid_per_attempt_wbwp": round(wbwp7["envelope_diagnostics"]["rates_per_attempt"]["xml_valid_single"], 4),
            "duplicate_envelopes_stock_to_wbwp": [
                stock7["envelope_diagnostics"]["duplicate_envelope"],
                wbwp7["envelope_diagnostics"]["duplicate_envelope"],
            ],
            "forbidden_calls_all_arms": 0,
            "stem_all_12_of_12": True,
        },
    }


def main() -> int:
    compiler_res = verify_atlas_lang_compiler_and_stability()
    exp3_res = verify_exp3_seq_mem_emit()
    t4_t7_res = verify_track4_and_track7()

    report = {
        "module": "repro_05_atlas_compiler_and_seq_emit",
        "status": "PASS",
        "atlas_lang_compiler": compiler_res,
        "exp3_seq_mem_emit": exp3_res,
        "track4_and_track7": t4_t7_res,
    }
    out_path = write_module_report("repro_05_atlas_compiler_and_seq_emit", report)
    print(f"[PASS] repro_05_atlas_compiler_and_seq_emit -> {out_path.name}")
    print(
        f"  ATLAS_Lang examples={compiler_res['n_examples_compiled']}/5 | "
        f"Exp3 indexed={exp3_res['indexed_target_value']} vs scalar={exp3_res['scalar_target_value']} "
        f"(p={exp3_res['mcnemar_indexed_vs_scalar_p']:.2e}) | "
        f"Track4 close={t4_t7_res['track4_n24']['base_closed']}->{t4_t7_res['track4_n24']['test_closed']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
