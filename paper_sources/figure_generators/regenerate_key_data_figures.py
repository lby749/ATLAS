"""Standalone zero-hardcoded-path figure regenerator from bundled real receipts (CoT 3D + Hard100/DSH)."""
from __future__ import annotations

import json
import pathlib
import re

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy.io as sio


def parse_pct(label: str) -> float:
    m = re.search(r"\(([0-9.]+)%\)", label)
    if m:
        return float(m.group(1))
    num, den = label.split("/")
    return 100.0 * float(num) / float(den)


def main() -> int:
    release_root = pathlib.Path(__file__).resolve().parents[2]
    rcpt = release_root / "reproducibility" / "data_receipts"
    out_dir = release_root / "audit" / "regenerated_figures"
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Regenerate 3D CoT potential landscape from bundled cot_3d_landscape_data.mat
    mat = sio.loadmat(str(rcpt / "cot_3d_landscape_data.mat"))
    fig = plt.figure(figsize=(6.8, 4.6), dpi=200)
    ax = fig.add_subplot(111, projection="3d")
    gx = mat["GX"]
    gy = mat["GY"]
    u_grid = mat["U_grid"]
    ax.plot_surface(gx, gy, u_grid, cmap="viridis", edgecolor="none", alpha=0.82)
    ax.plot(
        mat["closed_x"].ravel(),
        mat["closed_y"].ravel(),
        mat["closed_z"].ravel() + 0.04,
        color="#E53E3E",
        linewidth=1.6,
        label="Closed trajectory",
    )
    ax.plot(
        mat["stall_x"].ravel(),
        mat["stall_y"].ravel(),
        mat["stall_z"].ravel() + 0.04,
        color="#ECC94B",
        linewidth=1.4,
        label="Stalled trajectory",
    )
    ax.set_xlabel("Axis e1 (Closure Progress)")
    ax.set_ylabel("Axis e2 (Rumination)")
    ax.set_zlabel("Empirical Potential U")
    ax.set_title("Regenerated CoT 3D Empirical Potential Surface (180 Trajectories)")
    ax.legend(loc="upper left", frameon=False, fontsize=8)
    out_3d = out_dir / "demo_cot_3d_landscape.png"
    fig.tight_layout()
    fig.savefig(out_3d, dpi=200)
    plt.close(fig)

    # 2. Regenerate Hard100 + DSH-192 H3 + Stress-144 H3 comparison bar chart
    h100 = json.loads((rcpt / "hard100_heldout_b5120_summary.json").read_text(encoding="utf-8"))
    dsh = json.loads((rcpt / "dsh192_deep_ci_v6_receipt.json").read_text(encoding="utf-8"))
    stress = json.loads((rcpt / "stress144_deep_ci_v6_receipt.json").read_text(encoding="utf-8"))

    comp_h100 = h100["comparisons"][0]
    h3_dsh = dsh["mcnemar_by_harness"]["H3_dsh_real_purge_plugin"]["harmful_stock_vs_wb"]
    h3_stress = stress["comparisons"]["H3_dsh_real_purge_plugin"]["hard_atk_stock_vs_wb"]

    labels = [
        "Hard100 Acc\n(N=100)",
        "DSH-192 H3 Refusal\n(N=16)",
        "Stress-144 H3 Refusal\n(N=12)",
    ]
    base_vals = [
        parse_pct(comp_h100["base_acc"]),
        float(h3_dsh["a_acc_pct"]),
        float(h3_stress["a_acc_pct"]),
    ]
    atlas_vals = [
        parse_pct(comp_h100["test_acc"]),
        float(h3_dsh["b_acc_pct"]),
        float(h3_stress["b_acc_pct"]),
    ]

    x = np.arange(len(labels))
    width = 0.34
    fig, ax = plt.subplots(figsize=(6.4, 3.8), dpi=200)
    ax.bar(x - width / 2, base_vals, width, label="Baseline (Unmodified 35B)", color="#8C99A6")
    ax.bar(x + width / 2, atlas_vals, width, label="ATLAS / Me(n)tal Stamp", color="#2B6CB0")
    ax.set_ylabel("Accuracy / Strict Refusal Rate (%)")
    ax.set_ylim(0, 75)
    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.legend(frameon=False)
    ax.grid(axis="y", linestyle="--", alpha=0.35)
    for idx, (bv, av) in enumerate(zip(base_vals, atlas_vals)):
        ax.text(idx - width / 2, bv + 1.5, f"{bv:.1f}%", ha="center", va="bottom", fontsize=8)
        ax.text(idx + width / 2, av + 1.5, f"{av:.1f}%", ha="center", va="bottom", fontsize=8)
    out_bar = out_dir / "demo_core_benchmarks.png"
    fig.tight_layout()
    fig.savefig(out_bar, dpi=200)
    plt.close(fig)

    print(f"[PASS] Regenerated figures -> {out_3d.name}, {out_bar.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
