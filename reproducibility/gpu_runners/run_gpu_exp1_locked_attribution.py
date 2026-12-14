"""Parameterized GPU Runner for Exp 1: Locked-Cache Exact Attribution (Hard100 V3k vs No-Op)."""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from typing import Any


LOCKED_CACHE_FLAGS = [
    "--expert-cache",
    "3072",
    "--resident-budget-gib",
    "4",
    "--prefill-cpu-share",
    "0",
    "--short-read",
    "0",
    "--reproducible",
    "--adapt-swaps",
    "0",
]


def build_basalt_command(
    basalt_exe: pathlib.Path,
    model_pack: pathlib.Path,
    prompt_file: pathlib.Path,
    out_log: pathlib.Path,
    budget: int,
    spec_drafts: int,
    wb_bank: pathlib.Path | None = None,
) -> list[str]:
    """Build a space-safe argv list for Basalt-ATLAS execution."""
    cmd = [
        str(basalt_exe),
        "--pack",
        str(model_pack),
        "--prompt-file",
        str(prompt_file),
        "--max-tokens",
        str(budget),
        "--spec",
        str(spec_drafts),
        "--temp",
        "0",
        "--log-tokens",
        str(out_log),
        *LOCKED_CACHE_FLAGS,
    ]
    if wb_bank is not None:
        cmd.extend(["--wb-isa-bank", str(wb_bank)])
    return cmd


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Exp 1 locked-cache exact attribution on Qwen4-35B-A3B via Basalt-ATLAS."
    )
    parser.add_argument("--basalt-exe", default=os.environ.get("BASALT_EXE", ""), help="Path to basalt binary.")
    parser.add_argument("--model-pack", default=os.environ.get("QWEN4_PACK", ""), help="Path to Qwen4-35B-A3B .basalt pack.")
    parser.add_argument("--wb-bank", default="", help="Optional V3k WB-ISA bank path.")
    parser.add_argument("--out-dir", default="exp1_gpu_out", help="Directory for output logs and receipt.")
    parser.add_argument("--budget", type=int, default=5120, help="Token budget (default 5120).")
    parser.add_argument("--spec", type=int, default=8, help="Speculative decode drafts (0 for greedy scalar, 8 for DFlash2).")
    parser.add_argument("--dry-run", action="store_true", help="Validate protocol and print command plan without GPU execution.")
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parents[2]
    receipt_path = release_root / "reproducibility" / "data_receipts" / "exp1_hard100_exact_attribution_receipt.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    target_ids: list[str] = receipt["target_ids"]
    min_gate_step = int(receipt["v3k_min_gate_step"])

    basalt_exe = pathlib.Path(args.basalt_exe) if args.basalt_exe else pathlib.Path("BASALT_EXE_PLACEHOLDER")
    model_pack = pathlib.Path(args.model_pack) if args.model_pack else pathlib.Path("QWEN4_PACK_PLACEHOLDER")
    wb_bank = pathlib.Path(args.wb_bank) if args.wb_bank else None
    out_dir = pathlib.Path(args.out_dir)

    sample_cmd = build_basalt_command(
        basalt_exe=basalt_exe,
        model_pack=model_pack,
        prompt_file=out_dir / f"{target_ids[0]}.prompt.txt",
        out_log=out_dir / f"{target_ids[0]}.tokens.jsonl",
        budget=args.budget,
        spec_drafts=args.spec,
        wb_bank=wb_bank,
    )

    plan: dict[str, Any] = {
        "runner": "run_gpu_exp1_locked_attribution",
        "dry_run": args.dry_run,
        "n_targets": len(target_ids),
        "target_ids": target_ids,
        "budget": args.budget,
        "v3k_min_gate_step": min_gate_step,
        "locked_cache_flags": LOCKED_CACHE_FLAGS,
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

    out_dir.mkdir(parents=True, exist_ok=True)
    for item_id in target_ids:
        prompt_file = out_dir / f"{item_id}.prompt.txt"
        if not prompt_file.exists():
            prompt_file.write_text(f"Solve problem {item_id} and enclose final answer in \\boxed{{}}.\n", encoding="utf-8")
        cmd = build_basalt_command(
            basalt_exe=basalt_exe,
            model_pack=model_pack,
            prompt_file=prompt_file,
            out_log=out_dir / f"{item_id}.tokens.jsonl",
            budget=args.budget,
            spec_drafts=args.spec,
            wb_bank=wb_bank,
        )
        proc = subprocess.run(cmd, check=False)
        if proc.returncode != 0:
            print(f"Basalt exited with code {proc.returncode} on {item_id}.", file=sys.stderr)
            return proc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
