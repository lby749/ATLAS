"""Audit or rebuild all 16 authoritative bilingual PDFs directly into the flat release root."""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import shutil
import subprocess
import sys
from typing import Any


PAPER_MANIFEST: list[tuple[str, str, str, int]] = [
    ("01_Main_ATLAS_en.pdf", "paper_atlas_bilingual", "atlas_en.tex", 23),
    ("01_Main_ATLAS_zh.pdf", "paper_atlas_bilingual", "atlas_zh.tex", 21),
    ("02_Companion_Mental_Stamp_en.pdf", "paper_mental_stamp_bilingual", "mental_stamp_en.tex", 15),
    ("02_Companion_Mental_Stamp_zh.pdf", "paper_mental_stamp_bilingual", "mental_stamp_zh.tex", 13),
    ("03_Sister1_RMSNorm_DiT_en.pdf", "sister1_rmsnorm_dit_bilingual", "sister1_en.tex", 11),
    ("03_Sister1_RMSNorm_DiT_zh.pdf", "sister1_rmsnorm_dit_bilingual", "sister1_zh.tex", 11),
    ("04_Sister2_Dynamic_fMRI_en.pdf", "sister2_dynamic_fmri_atlas_bilingual", "sister2_en.tex", 10),
    ("04_Sister2_Dynamic_fMRI_zh.pdf", "sister2_dynamic_fmri_atlas_bilingual", "sister2_zh.tex", 10),
    ("05_Sister3_CoT_Physics_en.pdf", "sister3_cot_stat_physics_bilingual", "sister3_en.tex", 11),
    ("05_Sister3_CoT_Physics_zh.pdf", "sister3_cot_stat_physics_bilingual", "sister3_zh.tex", 10),
    ("06_Sister4_ATLAS_Language_en.pdf", "sister4_atlas_language_forging_bilingual", "sister4_en.tex", 10),
    ("06_Sister4_ATLAS_Language_zh.pdf", "sister4_atlas_language_forging_bilingual", "sister4_zh.tex", 9),
    ("07_Sister5_LowBit_Eval_en.pdf", "sister5_lowbit_eval_sensing_bilingual", "sister5_en.tex", 11),
    ("07_Sister5_LowBit_Eval_zh.pdf", "sister5_lowbit_eval_sensing_bilingual", "sister5_zh.tex", 10),
    ("08_Sister6_Active_Forensics_en.pdf", "sister6_active_forensics_sensing_bilingual", "sister6_en.tex", 12),
    ("08_Sister6_Active_Forensics_zh.pdf", "sister6_active_forensics_sensing_bilingual", "sister6_zh.tex", 11),
]


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def count_pdf_pages(path: pathlib.Path) -> int:
    try:
        import pymupdf  # type: ignore

        with pymupdf.open(str(path)) as doc:
            return len(doc)
    except Exception:
        from pypdf import PdfReader  # type: ignore

        return len(PdfReader(str(path)).pages)


def audit_papers(release_root: pathlib.Path) -> dict[str, Any]:
    ps_dir = release_root / "paper_sources"
    records: list[dict[str, Any]] = []
    errors: list[str] = []

    for root_pdf, sub_dir, tex_name, expected_pages in PAPER_MANIFEST:
        pdf_path = release_root / root_pdf
        tex_path = ps_dir / sub_dir / tex_name
        exists_pdf = pdf_path.exists()
        exists_tex = tex_path.exists()
        pages = count_pdf_pages(pdf_path) if exists_pdf else 0
        size_bytes = pdf_path.stat().st_size if exists_pdf else 0
        digest = sha256_file(pdf_path) if exists_pdf else ""

        if not exists_pdf:
            errors.append(f"Missing root PDF: {root_pdf}")
        if not exists_tex:
            errors.append(f"Missing TeX source: {sub_dir}/{tex_name}")
        if exists_pdf and pages < 5:
            errors.append(f"Unexpected low page count for {root_pdf}: {pages}")

        records.append(
            {
                "root_pdf": root_pdf,
                "tex_source": f"paper_sources/{sub_dir}/{tex_name}",
                "exists_pdf": exists_pdf,
                "exists_tex": exists_tex,
                "pages": pages,
                "expected_pages": expected_pages,
                "bytes": size_bytes,
                "sha256": digest,
            }
        )

    # Check editable Codex SVG sources
    svg_dir = ps_dir / "svg_sources_codex_63a"
    svg_files = sorted(svg_dir.rglob("*.svg")) if svg_dir.exists() else []
    if len(svg_files) < 20:
        errors.append(f"Expected >= 20 editable SVG sources in svg_sources_codex_63a, found {len(svg_files)}")

    # Ensure no stray duplicate root-level paper PDFs remain inside paper_sources/<paper_dir>/
    nested_paper_pdfs = []
    for _, sub_dir, tex_name, _ in PAPER_MANIFEST:
        cand = ps_dir / sub_dir / tex_name.replace(".tex", ".pdf")
        if cand.exists():
            nested_paper_pdfs.append(str(cand.relative_to(release_root)))
    if nested_paper_pdfs:
        errors.append(f"Found duplicate nested compiled paper PDFs: {nested_paper_pdfs}")

    return {
        "status": "PASS" if not errors else "FAIL",
        "n_root_pdfs": len(records),
        "n_editable_svgs": len(svg_files),
        "errors": errors,
        "papers": records,
    }


def rebuild_all_papers(release_root: pathlib.Path) -> int:
    ps_dir = release_root / "paper_sources"
    xelatex = shutil.which("xelatex")
    bibtex = shutil.which("bibtex")
    if not xelatex or not bibtex:
        print("xelatex or bibtex not found in PATH.", file=sys.stderr)
        return 2

    for root_pdf, sub_dir, tex_name, _ in PAPER_MANIFEST:
        work_dir = ps_dir / sub_dir
        stem = tex_name[:-4]
        print(f"[BUILD] {sub_dir}/{tex_name} -> {root_pdf}")
        for step_cmd in (
            [xelatex, "-interaction=nonstopmode", "-halt-on-error", tex_name],
            [bibtex, stem],
            [xelatex, "-interaction=nonstopmode", "-halt-on-error", tex_name],
            [xelatex, "-interaction=nonstopmode", "-halt-on-error", tex_name],
        ):
            proc = subprocess.run(step_cmd, cwd=str(work_dir), capture_output=True, text=True, check=False)
            if proc.returncode != 0:
                print(f"Build failed on {tex_name}: {step_cmd}\n{proc.stdout[-800:]}", file=sys.stderr)
                return proc.returncode

        built_pdf = work_dir / f"{stem}.pdf"
        shutil.copy2(built_pdf, release_root / root_pdf)
        # Clean auxiliary and nested duplicate PDF so root stays the single flat paper location
        for ext in (".aux", ".bbl", ".blg", ".log", ".out", ".toc", ".pdf"):
            aux_p = work_dir / f"{stem}{ext}"
            if aux_p.exists():
                aux_p.unlink()
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit or rebuild all 16 flat bilingual ATLAS papers.")
    parser.add_argument("--audit-only", action="store_true", help="Verify all 16 flat PDFs and TeX/SVG sources.")
    parser.add_argument("--rebuild", action="store_true", help="Recompile all 16 PDFs with XeLaTeX + BibTeX into root.")
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parent.parent
    if args.rebuild:
        rc = rebuild_all_papers(release_root)
        if rc != 0:
            return rc

    report = audit_papers(release_root)
    out = release_root / "audit" / "paper_portfolio_audit.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
    print(
        f"[{report['status']}] paper_portfolio_audit -> {out.name} "
        f"(root_pdfs={report['n_root_pdfs']}/16, svgs={report['n_editable_svgs']})"
    )
    if report["errors"]:
        for err in report["errors"]:
            print(f"  ERROR: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
