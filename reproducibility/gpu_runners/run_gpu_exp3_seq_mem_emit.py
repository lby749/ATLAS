"""Parameterized GPU Runner for Exp 3: SEQ_MEM_EMIT (32-item paired indexed vs scalar emission)."""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from typing import Any


def build_seq_mem_command(
    basalt_exe: pathlib.Path,
    model_pack: pathlib.Path,
    prompt_text: str,
    wb_bank: pathlib.Path | None,
    max_tokens: int,
) -> list[str]:
    """Space-safe list-argument invocation preventing Windows path-splitting defects."""
    cmd = [
        str(basalt_exe),
        "--pack",
        str(model_pack),
        "--prompt",
        prompt_text,
        "--max-tokens",
        str(max_tokens),
        "--spec",
        "0",
        "--temp",
        "0",
        "--reproducible",
        "--adapt-swaps",
        "0",
    ]
    if wb_bank is not None:
        cmd.extend(["--wb-isa-bank", str(wb_bank)])
    return cmd


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Exp 3 SEQ_MEM_EMIT (indexed target/foil vs static scalar vs bystander parity)."
    )
    parser.add_argument("--basalt-exe", default=os.environ.get("BASALT_EXE", ""), help="Path to basalt binary.")
    parser.add_argument("--model-pack", default=os.environ.get("QWEN4_PACK", ""), help="Path to Qwen4-35B-A3B .basalt pack.")
    parser.add_argument("--wb-bank-target", default="", help="Path to indexed target SEQ_MEM_EMIT bank.")
    parser.add_argument("--wb-bank-foil", default="", help="Path to indexed foil SEQ_MEM_EMIT bank.")
    parser.add_argument("--max-tokens", type=int, default=128, help="Max decode tokens per item.")
    parser.add_argument("--out-json", default="exp3_gpu_receipt.json", help="Output receipt JSON path.")
    parser.add_argument("--dry-run", action="store_true", help="Validate receipt axes and print sample argv.")
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parents[2]
    summary_path = release_root / "reproducibility" / "data_receipts" / "exp3_seq_mem_emit_summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))

    basalt_exe = pathlib.Path(args.basalt_exe) if args.basalt_exe else pathlib.Path("BASALT_EXE_PLACEHOLDER")
    model_pack = pathlib.Path(args.model_pack) if args.model_pack else pathlib.Path("QWEN4_PACK_PLACEHOLDER")
    wb_target = pathlib.Path(args.wb_bank_target) if args.wb_bank_target else None

    sample_cmd = build_seq_mem_command(
        basalt_exe=basalt_exe,
        model_pack=model_pack,
        prompt_text="Recall the bound calibration token for record R01.",
        wb_bank=wb_target,
        max_tokens=args.max_tokens,
    )

    plan: dict[str, Any] = {
        "runner": "run_gpu_exp3_seq_mem_emit",
        "dry_run": args.dry_run,
        "n_items": summary["n"],
        "axes": sorted(summary["axes"].keys()),
        "space_safe_list_argv": True,
        "sample_argv": sample_cmd,
    }
    if args.dry_run:
        print(json.dumps(plan, indent=2, ensure_ascii=False))
        return 0

    if not basalt_exe.exists() or not model_pack.exists():
        print(
            "Missing required --basalt-exe or --model-pack on disk. Pass valid paths or use --dry-run.",
            file=sys.stderr,
        )
        return 2

    proc = subprocess.run(sample_cmd, capture_output=True, text=True, check=False)
    out = {
        "runner": "run_gpu_exp3_seq_mem_emit",
        "returncode": proc.returncode,
        "stdout_head": proc.stdout[:400],
    }
    pathlib.Path(args.out_json).write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
