"""Master verification orchestrator for the ATLAS 8-Paper Release & Reproducibility Package."""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time
import zipfile
from typing import Any


FORBIDDEN_HARDCODED_PATTERNS = [
    r"New folder \(8\)",
    r"O:\\v12_7",
    r"O:/v12_7",
    r"D:\\basalt_models",
    r"F:\\Krea2",
]

FORBIDDEN_HYPE_WORDS = [
    "\u65d7\u8230",
    "Flagship",
    "\u538b\u6d4b",
    "\u94f8\u523b",
    "\u53cd\u8d85",
    "\u6e05\u96f6",
    "\u6d17\u58f3",
    "\u8111\u8865",
    "\u8ba4\u6002",
]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_step(label: str, cmd: list[str], cwd: pathlib.Path) -> dict[str, Any]:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=False)
    elapsed = round(time.perf_counter() - t0, 3)
    status = "PASS" if proc.returncode == 0 else "FAIL"
    print(f"[{status}] {label} ({elapsed:.2f}s)")
    if proc.stdout.strip():
        for line in proc.stdout.strip().splitlines()[-4:]:
            print(f"    {line}")
    if proc.returncode != 0 and proc.stderr.strip():
        for line in proc.stderr.strip().splitlines()[-8:]:
            print(f"    ERR: {line}", file=sys.stderr)
    return {
        "label": label,
        "status": status,
        "returncode": proc.returncode,
        "elapsed_s": elapsed,
        "stdout_tail": proc.stdout.strip().splitlines()[-6:],
        "stderr_tail": proc.stderr.strip().splitlines()[-6:],
    }


def run_engineering_checks(release_root: pathlib.Path) -> dict[str, Any]:
    eng = release_root / "engineering"
    results: list[dict[str, Any]] = []

    # 1. ATLAS_Lang full unit test suite
    atlas_dir = eng / "ATLAS_Lang"
    results.append(
        run_step(
            "ATLAS_Lang unit tests",
            [sys.executable, "-B", "-X", "utf8", "-m", "unittest", "discover", "-s", "tests"],
            atlas_dir,
        )
    )

    # 2. Engineering source tree & syntax/CRC verification
    checks: dict[str, bool] = {}
    errors: list[str] = []

    req_files = [
        eng / "ATLAS_Lang" / "wb_isa_v4_abi.h",
        eng / "ModelSandbox" / "README.md",
        eng / "ModelSandbox" / "inspect_worker.py",
        eng / "ModelSandbox" / "compression_worker.py",
        eng / "Basalt-ATLAS" / "wb_isa_v4_abi.h",
        eng / "Basalt-ATLAS" / "basalt_v12_7_openai_server.py",
        eng / "Basalt-ATLAS" / "bench_t4_sm75_roofline_and_parity.cu",
        eng / "Basalt-ATLAS" / "engine_sm120_rtx5070" / "CMakeLists.txt",
        eng / "Basalt-ATLAS" / "engine_sm120_rtx5070" / "src" / "models" / "qwen4exp" / "kernels" / "cvec.cu",
        eng / "Basalt-ATLAS" / "engine_sm75_colab_t4" / "CMakeLists.txt",
        eng / "Basalt-ATLAS" / "rtx5070_sm120_round11_nvfp4_int8_down_kit.zip",
    ]
    for p in req_files:
        ok = p.exists() and p.stat().st_size > 0
        checks[str(p.relative_to(eng))] = ok
        if not ok:
            errors.append(f"Missing engineering asset: {p.relative_to(release_root)}")

    # Python AST syntax check on key engineering Python files
    py_targets = [
        eng / "Basalt-ATLAS" / "basalt_v12_7_openai_server.py",
        eng / "ModelSandbox" / "inspect_worker.py",
        eng / "ModelSandbox" / "compression_worker.py",
    ]
    for pyp in py_targets:
        if pyp.exists():
            try:
                ast.parse(pyp.read_text(encoding="utf-8"))
                checks[f"ast:{pyp.name}"] = True
            except SyntaxError as exc:
                checks[f"ast:{pyp.name}"] = False
                errors.append(f"SyntaxError in {pyp.name}: {exc}")

    # Verify ZIP archive CRC integrity
    kit_zip = eng / "Basalt-ATLAS" / "rtx5070_sm120_round11_nvfp4_int8_down_kit.zip"
    if kit_zip.exists():
        with zipfile.ZipFile(kit_zip, "r") as zf:
            bad = zf.testzip()
            checks["zip_crc:rtx5070_round11_kit"] = bad is None
            if bad is not None:
                errors.append(f"Corrupt member in round11 zip: {bad}")

    source_step = {
        "label": "Engineering source integrity & AST/CRC checks",
        "status": "PASS" if not errors else "FAIL",
        "checks": checks,
        "errors": errors,
    }
    print(f"[{source_step['status']}] {source_step['label']} ({len(checks)} checks)")
    results.append(source_step)
    return {
        "status": "PASS" if all(r["status"] == "PASS" for r in results) else "FAIL",
        "steps": results,
    }


def run_sanitization_and_manifest(release_root: pathlib.Path) -> dict[str, Any]:
    """Audit all rewritten scripts and docs for hardcoded paths, punctuation rules, and hype words."""
    rewritten_files: list[pathlib.Path] = []
    for name in ("run_all.py", "Run-All.ps1", "README.md", "REPRODUCIBILITY_GUIDE.md"):
        p = release_root / name
        if p.exists():
            rewritten_files.append(p)
    for rel_dir in ("formal_lean4", "reproducibility", "paper_sources"):
        d = release_root / rel_dir
        if d.exists():
            for ext in ("*.py", "*.ps1", "*.md"):
                for p in d.rglob(ext):
                    if "data_receipts" in p.parts or "svg_sources_codex_63a" in p.parts:
                        continue
                    # Skip original portfolio verifier scripts inside formal_lean4/portfolio_core or v12_4_cot_ffn
                    if "portfolio_core" in p.parts or "v12_4_cot_ffn" in p.parts:
                        continue
                    rewritten_files.append(p)
    eng_readme = release_root / "engineering" / "README.md"
    if eng_readme.exists():
        rewritten_files.append(eng_readme)

    rewritten_files = sorted(set(rewritten_files))
    violations: list[dict[str, Any]] = []

    for p in rewritten_files:
        txt = p.read_text(encoding="utf-8")
        rel = str(p.relative_to(release_root))
        # Skip self-definition literals inside run_all.py
        if p.name == "run_all.py":
            continue
        for pat in FORBIDDEN_HARDCODED_PATTERNS:
            if re.search(pat, txt):
                violations.append({"file": rel, "type": "hardcoded_path", "pattern": pat})
        for hw in FORBIDDEN_HYPE_WORDS:
            if hw in txt:
                violations.append({"file": rel, "type": "hype_word", "word": hw})
        if "\uff01" in txt:
            violations.append({"file": rel, "type": "chinese_exclamation"})
        if p.suffix.lower() in (".md", ".ps1"):
            if "!" in txt:
                violations.append({"file": rel, "type": "ascii_exclamation"})
        elif p.suffix.lower() == ".py":
            # Allow != operator in Python code; forbid standalone ! in prose/comments/strings
            stripped = txt.replace("!=", "")
            if "!" in stripped:
                violations.append({"file": rel, "type": "ascii_exclamation_in_py"})

    # Build SHA-256 manifest for current preprint PDFs, rewritten scripts/docs, and Lean 4 files
    manifest_entries: dict[str, dict[str, Any]] = {}
    targets: list[pathlib.Path] = []
    targets.extend(sorted((release_root / "preprints" / "2026-12-14").glob("*.pdf")))
    targets.extend(rewritten_files)
    targets.extend(sorted((release_root / "formal_lean4").rglob("*.lean")))
    for p in sorted(set(targets)):
        if p.is_file():
            manifest_entries[str(p.relative_to(release_root)).replace("\\", "/")] = {
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
            }

    audit_dir = release_root / "audit"
    audit_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = audit_dir / "SHA256_MANIFEST.json"
    manifest_path.write_text(
        json.dumps({"total_files": len(manifest_entries), "files": manifest_entries}, indent=2, ensure_ascii=False),
        encoding="utf-8",
    )

    status = "PASS" if not violations else "FAIL"
    print(f"[{status}] Sanitization & SHA-256 manifest ({len(rewritten_files)} audited, {len(violations)} violations)")
    for v in violations[:10]:
        print(f"    VIOLATION: {v}", file=sys.stderr)
    return {
        "status": status,
        "audited_rewritten_files": len(rewritten_files),
        "violations": violations,
        "sha256_manifest_count": len(manifest_entries),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run full verification suite for the ATLAS Release Package.")
    parser.add_argument(
        "--mode",
        choices=["all", "cpu", "lean", "eng", "papers", "audit"],
        default="all",
        help="Verification scope (default: all).",
    )
    parser.add_argument("--rebuild-papers", action="store_true", help="Recompile all 16 PDFs via XeLaTeX + BibTeX.")
    parser.add_argument(
        "--clean-lake-cache",
        action="store_true",
        help="Remove temporary .lake build caches after Lean 4 verification completes.",
    )
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parent
    audit_dir = release_root / "audit"
    audit_dir.mkdir(parents=True, exist_ok=True)

    summary: dict[str, Any] = {
        "mode": args.mode,
        "release_root_name": release_root.name,
        "sections": {},
    }
    overall_ok = True

    if args.mode in ("all", "lean"):
        lean_cmd = [sys.executable, str(release_root / "formal_lean4" / "verify_all_lean4.py")]
        res = run_step("Lean 4.35.0 full formal verification (43 .lean files)", lean_cmd, release_root)
        summary["sections"]["lean4"] = res
        overall_ok = overall_ok and (res["status"] == "PASS")
        if args.clean_lake_cache and res["status"] == "PASS":
            for sub in ("portfolio_core", "v12_4_cot_ffn"):
                lake_dir = release_root / "formal_lean4" / sub / ".lake"
                if lake_dir.exists():
                    shutil.rmtree(lake_dir, ignore_errors=True)

    if args.mode in ("all", "cpu"):
        cpu_steps: list[dict[str, Any]] = []
        repro_dir = release_root / "reproducibility"
        for script_name in [
            "repro_01_rmsnorm_kkt_and_quadrature.py",
            "repro_02_fmri_pullback_and_gating.py",
            "repro_03_cot_physics_and_statistics.py",
            "repro_04_mental_stamp_safety_and_state.py",
            "repro_05_atlas_compiler_and_seq_emit.py",
            "repro_06_lowbit_eval_and_forensics.py",
        ]:
            cpu_steps.append(run_step(script_name, [sys.executable, str(repro_dir / script_name)], release_root))

        gpu_dir = repro_dir / "gpu_runners"
        for runner_name in [
            "run_gpu_exp1_locked_attribution.py",
            "run_gpu_exp3_seq_mem_emit.py",
            "run_gpu_hard100_zc60_budget_clock.py",
            "run_gpu_mental_stamp_11k_blind.py",
        ]:
            cpu_steps.append(
                run_step(
                    f"{runner_name} --dry-run",
                    [sys.executable, str(gpu_dir / runner_name), "--dry-run"],
                    release_root,
                )
            )
        cpu_steps.append(
            run_step(
                "regenerate_key_data_figures.py",
                [
                    sys.executable,
                    str(release_root / "paper_sources" / "figure_generators" / "regenerate_key_data_figures.py"),
                ],
                release_root,
            )
        )
        sec_ok = all(s["status"] == "PASS" for s in cpu_steps)
        summary["sections"]["cpu_reproducibility"] = {
            "status": "PASS" if sec_ok else "FAIL",
            "steps": cpu_steps,
        }
        overall_ok = overall_ok and sec_ok

    if args.mode in ("all", "eng"):
        eng_res = run_engineering_checks(release_root)
        summary["sections"]["engineering"] = eng_res
        overall_ok = overall_ok and (eng_res["status"] == "PASS")

    if args.mode in ("all", "papers"):
        paper_cmd = [sys.executable, str(release_root / "paper_sources" / "build_all_papers.py")]
        paper_cmd.append("--rebuild" if args.rebuild_papers else "--audit-only")
        res = run_step("Paper portfolio audit (16 flat root PDFs + 20 Codex SVGs)", paper_cmd, release_root)
        summary["sections"]["papers"] = res
        overall_ok = overall_ok and (res["status"] == "PASS")

    if args.mode in ("all", "audit"):
        aud_res = run_sanitization_and_manifest(release_root)
        summary["sections"]["sanitization_and_manifest"] = aud_res
        overall_ok = overall_ok and (aud_res["status"] == "PASS")

    summary["overall_status"] = "PASS" if overall_ok else "FAIL"
    master_path = audit_dir / "MASTER_VERIFICATION_REPORT.json"
    master_path.write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\n=== OVERALL STATUS: {summary['overall_status']} -> {master_path} ===")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
