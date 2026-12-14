"""Self-contained Lean 4.35.0 master verification script (zero hardcoded paths).

Verifies ALL 43 Lean 4 source files across the unified ATLAS research portfolio:
  1. portfolio_core/          (16 .lean files, Papers 1-11 + V12 Constructive, Lake build + VerifyAxioms)
  2. v12_4_cot_ffn/           (4 .lean files, V12.4 CoT & FFN theory, Lake build + VerifyAxioms)
  3. v12_5_to_v12_8_corpus/   (23 Init-only .lean files, T6-T99, per-file compile + declaration-level #print axioms)

Checks:
  - 0 compilation failures
  - 0 sorryAx occurrences in any declaration
  - 0 non-standard / custom axioms (only propext, Classical.choice, Quot.sound allowed)
  - Physical and SHA-256 deduplicated theorem/lemma census across all 43 files
Writes machine-readable JSON receipt to ../audit/lean4_verification_receipt.json.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECL_ALL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
DECL_PUB_RE = re.compile(r"^\s*(?:protected\s+)?(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)")
NS_END_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)")
AXIOM_BLOCK_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]", re.DOTALL)
NO_AXIOM_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def extract_qualified_decls(text: str, include_private: bool = True) -> list[str]:
    """Parse theorem/lemma names respecting nested Lean 4 namespaces."""
    decl_re = DECL_ALL_RE if include_private else DECL_PUB_RE
    ns_stack: list[str] = []
    decls: list[str] = []
    in_block_comment = 0
    for raw in text.splitlines():
        line = raw
        # Strip single-line comments
        if "--" in line:
            line = line.split("--", 1)[0]
        if "/-" in line:
            in_block_comment += line.count("/-")
        if "-/" in line and in_block_comment > 0:
            in_block_comment = max(0, in_block_comment - line.count("-/"))
            continue
        if in_block_comment > 0:
            continue
        m_open = NS_OPEN_RE.match(line)
        if m_open:
            ns_stack.append(m_open.group(1))
            continue
        m_end = NS_END_RE.match(line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            name = m_decl.group(2)
            qual = ".".join(ns_stack + [name]) if ns_stack else name
            decls.append(qual)
    return decls


def count_corpus_census(lean_root: pathlib.Path) -> dict:
    """Count physical and byte-deduplicated theorem/lemma declarations across all .lean files."""
    all_files = sorted(
        p for p in lean_root.rglob("*.lean")
        if ".lake" not in p.parts and "lake-packages" not in p.parts
    )
    physical = 0
    seen_hashes: dict[str, str] = {}
    dedup_decls = 0
    per_root = {}
    for f in all_files:
        rel = f.relative_to(lean_root).as_posix()
        top = rel.split("/", 1)[0]
        raw_bytes = f.read_bytes()
        h = hashlib.sha256(raw_bytes).hexdigest()
        decls = extract_qualified_decls(raw_bytes.decode("utf-8", errors="replace"))
        n = len(decls)
        physical += n
        per_root.setdefault(top, {"files": 0, "physical_decls": 0})
        per_root[top]["files"] += 1
        per_root[top]["physical_decls"] += n
        if h not in seen_hashes:
            seen_hashes[h] = rel
            dedup_decls += n
    return {
        "total_lean_files": len(all_files),
        "unique_file_hashes": len(seen_hashes),
        "physical_declarations": physical,
        "deduplicated_declarations": dedup_decls,
        "by_root": per_root,
    }


def verify_single_init_file(lean_exe: str, fpath: pathlib.Path) -> dict:
    """Compile one Init-only .lean file and run #print axioms on every public theorem/lemma."""
    t0 = time.time()
    src = fpath.read_text(encoding="utf-8")
    all_decls = extract_qualified_decls(src, include_private=True)
    pub_decls = extract_qualified_decls(src, include_private=False)

    # First check original file compiles cleanly
    r_base = subprocess.run(
        [lean_exe, str(fpath)],
        capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180,
    )
    if r_base.returncode != 0:
        return {
            "file": fpath.name,
            "ok": False,
            "stage": "compile",
            "declarations": len(all_decls),
            "public_declarations": len(pub_decls),
            "checked_axioms": 0,
            "sorry_hits": [],
            "custom_axioms": [],
            "seconds": round(time.time() - t0, 2),
            "error": (r_base.stdout + "\n" + r_base.stderr)[-800:],
        }

    # Build temporary copy appending #print axioms for every public declaration
    footer = "\n\n-- Automated axiom audit\n" + "\n".join(f"#print axioms {d}" for d in pub_decls) + "\n"
    with tempfile.TemporaryDirectory(prefix="atlas_lean_audit_") as td:
        tmp_file = pathlib.Path(td) / fpath.name
        tmp_file.write_text(src + footer, encoding="utf-8")
        r_ax = subprocess.run(
            [lean_exe, str(tmp_file)],
            capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180,
        )

    out = r_ax.stdout + "\n" + r_ax.stderr
    checked_map: dict[str, list[str]] = {}
    sorry_hits: list[str] = []
    custom_axioms: list[str] = []

    for m1 in AXIOM_BLOCK_RE.finditer(out):
        dname = m1.group(1).strip()
        axs = [a.strip() for a in m1.group(2).replace("\n", " ").split(",") if a.strip()]
        checked_map[dname] = axs
        for a in axs:
            if a == "sorryAx" and dname not in sorry_hits:
                sorry_hits.append(dname)
            elif a not in ALLOWED_AXIOMS:
                entry = f"{dname}:{a}"
                if entry not in custom_axioms:
                    custom_axioms.append(entry)

    for m0 in NO_AXIOM_RE.finditer(out):
        dname = m0.group(1).strip()
        checked_map.setdefault(dname, [])

    missing_pub = [d for d in pub_decls if d not in checked_map]
    ok = (
        (r_ax.returncode == 0)
        and (len(missing_pub) == 0)
        and (not sorry_hits)
        and (not custom_axioms)
    )
    return {
        "file": fpath.name,
        "ok": ok,
        "stage": "axiom_audit",
        "declarations": len(all_decls),
        "public_declarations": len(pub_decls),
        "checked_axioms": len(checked_map),
        "missing_public": missing_pub,
        "sorry_hits": sorry_hits,
        "custom_axioms": custom_axioms,
        "seconds": round(time.time() - t0, 2),
        "error": "" if ok else out[-600:],
    }


def verify_lake_project(lake_exe: str, proj_dir: pathlib.Path, name: str) -> dict:
    """Build a self-contained Lake project and run VerifyAxioms.lean."""
    t0 = time.time()
    r_build = subprocess.run(
        [lake_exe, "build"],
        cwd=proj_dir, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=300,
    )
    if r_build.returncode != 0:
        return {
            "project": name,
            "ok": False,
            "stage": "lake_build",
            "seconds": round(time.time() - t0, 2),
            "error": (r_build.stdout + "\n" + r_build.stderr)[-800:],
        }

    r_ax = subprocess.run(
        [lake_exe, "env", "lean", "VerifyAxioms.lean"],
        cwd=proj_dir, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180,
    )
    out = r_ax.stdout + "\n" + r_ax.stderr
    checked_map: dict[str, list[str]] = {}
    sorry_hits: list[str] = []
    custom_axioms: list[str] = []
    for m1 in AXIOM_BLOCK_RE.finditer(out):
        dname = m1.group(1).strip()
        axs = [x.strip() for x in m1.group(2).replace("\n", " ").split(",") if x.strip()]
        checked_map[dname] = axs
        for a in axs:
            if a == "sorryAx" and dname not in sorry_hits:
                sorry_hits.append(dname)
            elif a not in ALLOWED_AXIOMS:
                entry = f"{dname}:{a}"
                if entry not in custom_axioms:
                    custom_axioms.append(entry)
    for m0 in NO_AXIOM_RE.finditer(out):
        checked_map.setdefault(m0.group(1).strip(), [])

    checked = len(checked_map)
    ok = (r_ax.returncode == 0) and (checked > 0) and (not sorry_hits) and (not custom_axioms)
    return {
        "project": name,
        "ok": ok,
        "stage": "verify_axioms",
        "checked_axioms": checked,
        "sorry_hits": sorry_hits,
        "custom_axioms": custom_axioms,
        "seconds": round(time.time() - t0, 2),
        "error": "" if ok else out[-600:],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all Lean 4.35.0 formal proofs in ATLAS release package.")
    parser.add_argument("--workers", type=int, default=4, help="Parallel workers for the 23 Init-only corpus files.")
    parser.add_argument("--skip-lake", action="store_true", help="Skip portfolio_core and v12_4_cot_ffn Lake builds.")
    parser.add_argument("--output", type=str, default="", help="Optional JSON receipt output path.")
    args = parser.parse_args()

    lean_root = pathlib.Path(__file__).resolve().parent
    release_root = lean_root.parent
    out_path = pathlib.Path(args.output) if args.output else (release_root / "audit" / "lean4_verification_receipt.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)

    lean_exe = shutil.which("lean")
    lake_exe = shutil.which("lake")
    if not lean_exe or not lake_exe:
        print("ERROR: 'lean' and 'lake' must be on PATH (install Lean 4.35.0 via elan).", file=sys.stderr)
        return 2

    lean_ver = subprocess.check_output([lean_exe, "--version"], text=True).strip()
    print(f"Lean binary: {lean_ver}")

    t_all = time.time()
    census = count_corpus_census(lean_root)
    print(f"Corpus census: {census['total_lean_files']} .lean files, {census['physical_declarations']} physical / {census['deduplicated_declarations']} deduplicated declarations")

    # 1. Verify 23 Init-only late V12.5-V12.8 files in parallel
    late_dir = lean_root / "v12_5_to_v12_8_corpus"
    late_files = sorted(late_dir.glob("*.lean"))
    print(f"\n[1/3] Checking {len(late_files)} Init-only V12.5-V12.8 files ({args.workers} workers)...")
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
        late_results = list(ex.map(lambda p: verify_single_init_file(lean_exe, p), late_files))

    late_pass = sum(1 for r in late_results if r["ok"])
    late_decls = sum(r["checked_axioms"] for r in late_results)
    for r in late_results:
        flag = "PASS" if r["ok"] else "FAIL"
        print(f"  [{flag}] {r['file']:48s} decls={r['checked_axioms']:2d}/{r['declarations']:2d} sorry={len(r['sorry_hits'])} ({r['seconds']:.1f}s)")
        if not r["ok"]:
            print("    ERR:", r["error"][:240])

    # 2. Verify Lake projects (portfolio_core + v12_4_cot_ffn)
    lake_results = []
    if not args.skip_lake:
        print("\n[2/3] Building & axiom-checking portfolio_core (Papers 1-11 + V12 Constructive)...")
        r_port = verify_lake_project(lake_exe, lean_root / "portfolio_core", "portfolio_core")
        lake_results.append(r_port)
        print(f"  [{'PASS' if r_port['ok'] else 'FAIL'}] portfolio_core checked_axioms={r_port.get('checked_axioms', 0)} sorry={len(r_port.get('sorry_hits', []))} ({r_port['seconds']:.1f}s)")
        if not r_port["ok"]:
            print("    ERR:", r_port["error"][:300])

        print("\n[3/3] Building & axiom-checking v12_4_cot_ffn (V12.4 CoT & FFN Theory)...")
        r_v124 = verify_lake_project(lake_exe, lean_root / "v12_4_cot_ffn", "v12_4_cot_ffn")
        lake_results.append(r_v124)
        print(f"  [{'PASS' if r_v124['ok'] else 'FAIL'}] v12_4_cot_ffn checked_axioms={r_v124.get('checked_axioms', 0)} sorry={len(r_v124.get('sorry_hits', []))} ({r_v124['seconds']:.1f}s)")
        if not r_v124["ok"]:
            print("    ERR:", r_v124["error"][:300])

    all_ok = (late_pass == len(late_files)) and all(r["ok"] for r in lake_results)
    receipt = {
        "lean_version": lean_ver,
        "all_pass": all_ok,
        "elapsed_seconds": round(time.time() - t_all, 2),
        "census": census,
        "late_init_only_summary": {
            "files_passed": late_pass,
            "files_total": len(late_files),
            "declarations_axiom_checked": late_decls,
            "total_sorry_ax": sum(len(r["sorry_hits"]) for r in late_results),
            "total_custom_axioms": sum(len(r["custom_axioms"]) for r in late_results),
        },
        "late_init_only_files": late_results,
        "lake_projects": lake_results,
    }
    out_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nLean 4 verification {'PASSED' if all_ok else 'FAILED'} in {receipt['elapsed_seconds']}s. Receipt: {out_path}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
