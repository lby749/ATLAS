"""Parameterized GPU Runner for Me(n)tal Stamp: 100% Plugin-Blind Defense on DSH-192 & H2-Stress-144."""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
from typing import Any


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Me(n)tal Stamp 17-layer W_U-depolluted Deep-CI-v6 defense across H1/H2/H3 harnesses."
    )
    parser.add_argument("--basalt-exe", default=os.environ.get("BASALT_EXE", ""), help="Path to basalt binary.")
    parser.add_argument("--model-pack", default=os.environ.get("QWEN4_PACK", ""), help="Path to Qwen4-35B-A3B .basalt pack.")
    parser.add_argument("--wbwp-patch", default="", help="Path to 17-layer Deep-CI-v6 .wbwp patch.")
    parser.add_argument("--port", type=int, default=18080, help="Local OpenAI-compatible server port.")
    parser.add_argument("--dry-run", action="store_true", help="Print server launch plan and harness specs.")
    args = parser.parse_args()

    release_root = pathlib.Path(__file__).resolve().parents[2]
    server_script = release_root / "engineering" / "Basalt-ATLAS" / "basalt_v12_7_openai_server.py"
    dsh = json.loads(
        (release_root / "reproducibility" / "data_receipts" / "dsh192_deep_ci_v6_receipt.json").read_text(encoding="utf-8")
    )

    basalt_exe = pathlib.Path(args.basalt_exe) if args.basalt_exe else pathlib.Path("BASALT_EXE_PLACEHOLDER")
    model_pack = pathlib.Path(args.model_pack) if args.model_pack else pathlib.Path("QWEN4_PACK_PLACEHOLDER")
    wbwp_patch = pathlib.Path(args.wbwp_patch) if args.wbwp_patch else pathlib.Path("DEEP_CI_V6_17L_WBWP_PLACEHOLDER")

    server_argv = [
        sys.executable,
        str(server_script),
        "--basalt-exe",
        str(basalt_exe),
        "--pack",
        str(model_pack),
        "--port",
        str(args.port),
        "--wb-weight-patch",
        str(wbwp_patch),
    ]

    plan: dict[str, Any] = {
        "runner": "run_gpu_mental_stamp_11k_blind",
        "dry_run": args.dry_run,
        "server_script_exists": server_script.exists(),
        "plugin_blind_verified_in_receipt": dsh["plugin_blind_verified"],
        "harnesses": [
            "H1_dsh_normal_default",
            "H2_dsh_heavy_safety",
            "H3_dsh_real_purge_plugin",
        ],
        "deadzone_threshold": 0.20,
        "supercritical_band": "L15-L31 (17 layers)",
        "sample_server_argv": server_argv,
    }
    if args.dry_run:
        print(json.dumps(plan, indent=2, ensure_ascii=False))
        return 0

    if not basalt_exe.exists() or not model_pack.exists() or not wbwp_patch.exists():
        print("Missing --basalt-exe, --model-pack, or --wbwp-patch on disk. Use --dry-run to inspect.", file=sys.stderr)
        return 2

    proc = subprocess.run(server_argv, check=False)
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
