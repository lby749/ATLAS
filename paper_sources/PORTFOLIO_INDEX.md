# Paper Sources & Vector Asset Portfolio Index (`paper_sources/`)

# 八篇双语论文 LaTeX 源码与可编辑纯矢量 SVG 清单

All 16 compiled authoritative bilingual PDFs are placed flat at the package root (`../01_Main_ATLAS_en.pdf` through `../08_Sister6_Active_Forensics_zh.pdf`). This folder preserves the clean, self-contained LaTeX sources and editable vector figures needed to inspect or recompile every manuscript.

## 1. Manuscript Source Mapping (16 `.tex` Files)

| Root PDF | Source Directory | Authoritative TeX | Self-Contained Dependencies |
| --- | --- | --- | --- |
| `01_Main_ATLAS_{en,zh}.pdf` | `paper_atlas_bilingual/` | `atlas_en.tex`, `atlas_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `02_Companion_Mental_Stamp_{en,zh}.pdf` | `paper_mental_stamp_bilingual/` | `mental_stamp_en.tex`, `mental_stamp_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `03_Sister1_RMSNorm_DiT_{en,zh}.pdf` | `sister1_rmsnorm_dit_bilingual/` | `sister1_en.tex`, `sister1_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `04_Sister2_Dynamic_fMRI_{en,zh}.pdf` | `sister2_dynamic_fmri_atlas_bilingual/` | `sister2_en.tex`, `sister2_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `05_Sister3_CoT_Physics_{en,zh}.pdf` | `sister3_cot_stat_physics_bilingual/` | `sister3_en.tex`, `sister3_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `06_Sister4_ATLAS_Language_{en,zh}.pdf` | `sister4_atlas_language_forging_bilingual/` | `sister4_en.tex`, `sister4_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `07_Sister5_LowBit_Eval_{en,zh}.pdf` | `sister5_lowbit_eval_sensing_bilingual/` | `sister5_en.tex`, `sister5_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |
| `08_Sister6_Active_Forensics_{en,zh}.pdf` | `sister6_active_forensics_sensing_bilingual/` | `sister6_en.tex`, `sister6_zh.tex` | `paper_common_2col{,_zh}.sty`, `master_references.bib`, `figures/` |

## 2. Editable Pure-Vector SVG Sources (`svg_sources_codex_63a/`)

Contains all 20 editable bilingual vector methodology diagrams (`.svg` + lossless `.pdf` + `MANIFEST.md`) across `atlas/`, `mental_stamp/`, and `sisters/` (`1,850` DOM text elements, `0` collisions, `0` out-of-bounds, `0` embedded bitmaps).

## 3. Rebuilding or Auditing All 16 Papers

```powershell
# Audit all 16 flat root PDFs, TeX sources, and 20 editable SVGs
python paper_sources\build_all_papers.py --audit-only

# Full XeLaTeX + BibTeX recompile directly into the flat root directory
python paper_sources\build_all_papers.py --rebuild
```
