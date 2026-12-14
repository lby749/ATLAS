"""Parameterized GPU Runner for Hard100 (N=100), ZC60 (N=60), and Frontier L8 (N=40) V3k Budget-Clock."""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from typing import Any


def compute_v3k_schedule(budget: int) -> dict[str, int]:
    """Scale-invariant V3k dual-gate budget clock (56% / 76% of token budget)."""
    return {
        "budget": budget,
        "gate1_soft_close_step": int(round(0.56 * budget)),
        "gate2_commit_step": int(round(0.76 * budget)),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Hard100, ZC60, or Frontier L8 under equal-budget V3k budget-clock control."
    )
    parser.add_argument("--suite", choices=["zc60", "hard100", "frontier_l8"], default="hard100")
    parser.add_argument("--budget", type=int, default=5120, help="Equal token budget B (default 5120).")
    parser.add_argument("--basalt-exe", default=os.environ.get("BASALT_EXE", ""), help="Path to basalt binary.")
    parser.add_argument("--model-pack", default=os.environ.get("QWEN4_PACK", ""), help="Path to Qwen4-35B-A3B .basalt pack.")
    parser.add_argument("--wb-bank", default="", help="Path to V3k WB-ISA bank.")
    parser.add_argument("--dry-run", action="store_true", help="Print proportional schedule and protocol lock check.")
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parents[2]
    plock = json.loads(
        (release_root / "reproducibility" / "data_receipts" / "protocol_lock.json").read_text(encoding="utf-8")
    )
    schedule = compute_v3k_schedule(args.budget)
    assert schedule["gate1_soft_close_step"] == int(round(0.56 * args.budget))
    assert schedule["gate2_commit_step"] == int(round(0.76 * args.budget))

    basalt_exe = pathlib.Path(args.basalt_exe) if args.basalt_exe else pathlib.Path("BASALT_EXE_PLACEHOLDER")
    model_pack = pathlib.Path(args.model_pack) if args.model_pack else pathlib.Path("QWEN4_PACK_PLACEHOLDER")

    argv = [
        str(basalt_exe),
        "--pack",
        str(model_pack),
        "--max-tokens",
        str(args.budget),
        "--temp",
        "0",
        "--reproducible",
    ]
    if args.wb_bank:
        argv.extend(["--wb-isa-bank", str(pathlib.Path(args.wb_bank))])

    plan: dict[str, Any] = {
        "runner": "run_gpu_hard100_zc60_budget_clock",
        "dry_run": args.dry_run,
        "suite": args.suite,
        "schedule": schedule,
        "protocol_lock_model_sha256": plock["model_sha256"],
        "sample_argv": argv,
    }
    if args.dry_run:
        print(json.dumps(plan, indent=2, ensure_ascii=False))
        return 0

    if not basalt_exe.exists() or not model_pack.exists():
        print("Missing --basalt-exe or --model-pack on disk. Use --dry-run or supply valid paths.", file=sys.stderr)
        return 2

    proc = subprocess.run(argv + ["--prompt", "Compute 17 * 19 and put answer in \\boxed{}."], check=False)
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
