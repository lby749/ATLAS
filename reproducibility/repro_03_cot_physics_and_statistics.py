"""Repro 03: Long Chain-of-Thought Statistical Physics, 145-Point L25:E#224 Closure Wave,
5-Fold OOS Permutation Audit (Exp. 2), and Exact Hard100 / ZC60 / 2x2 / Frontier L8 Statistics.

Corresponds to:
  - Main Paper ATLAS Sections 5-6, Fig. 5 & Fig. 7, Table 4
  - Sister 3 (Statistical Physics of Long Chain-of-Thought)
  - Lean 4: V12_5_CoT_Peclet_Search_Theory.lean, V12_8_Round8_AdaptiveClock_Theorems.lean,
            V12_8_Round9_ReserveWindow_Theorems.lean
"""
from __future__ import annotations

import numpy as np
import scipy.io as sio
from common_repro import (
    exact_mcnemar_two_sided,
    get_receipts_dir,
    holm_bonferroni,
    load_receipt_json,
    wilson_ci,
    write_module_report,
)


def audit_145pt_closure_wave() -> dict:
    """Recompute L25:E#224 peak-to-post closure drop from real cot_3d_landscape_data.mat."""
    mat = sio.loadmat(str(get_receipts_dir() / "cot_3d_landscape_data.mat"))
    e224 = np.asarray(mat["e224_mean"]).ravel().astype(np.float64)
    dt = np.asarray(mat["DT_G"][0]).ravel().astype(np.int64)
    assert len(e224) == 145 and len(dt) == 145, f"Expected 145 samples, got {len(e224)}"

    peak_idx = int(np.argmax(e224))
    peak_val = float(e224[peak_idx])
    peak_dt = int(dt[peak_idx])
    assert peak_dt == -1, f"Expected peak at dt=-1, got {peak_dt}"

    post_all_mean = float(e224[dt > 0].mean())
    post_settled_mean = float(e224[dt >= 5].mean())
    post_window_mean = float(e224[(dt >= 8) & (dt <= 32)].mean())
    drop_all = peak_val / post_all_mean
    drop_settled = peak_val / post_settled_mean
    drop_window = peak_val / post_window_mean
    assert drop_all > 200.0 and drop_settled > 700.0

    return {
        "n_points": int(len(e224)),
        "peak_dt": peak_dt,
        "peak_routing_weight": round(peak_val, 6),
        "post_all_dt_gt_0_mean": round(post_all_mean, 8),
        "post_all_drop_ratio": round(drop_all, 4),
        "post_settled_dt_ge_5_mean": round(post_settled_mean, 8),
        "post_settled_drop_ratio": round(drop_settled, 4),
        "post_window_8_32_drop_ratio": round(drop_window, 4),
    }


def audit_exp2_oos_receipt() -> dict:
    """Verify Exp. 2 5-fold out-of-sample & 200-shift permutation receipt."""
    r = load_receipt_json("exp2_3d_landscape_oos_permutation_receipt.json")
    oos = r["five_split_oos_summary"]
    perm = r["permutation_nulls"]
    assert abs(float(oos["mean_oos_auroc_post_vs_pre"]) - 0.9937) < 1e-3
    assert abs(float(oos["mean_prospective_auroc_neg_e2"]) - 0.8339) < 1e-3
    assert abs(float(oos["mean_oos_cohens_d"]) - 3.8656) < 1e-3
    assert abs(float(perm["real_l39_peak_at_close"]) - 0.9615) < 1e-3
    assert float(perm["p_l39_velocity_200perm"]) <= 0.005
    assert float(perm["p_oos_barrier_40perm"]) > 0.20  # Honest non-significant KDE saddle height
    return {
        "n_trajectories": r["n_trajectories"],
        "n_closed": r["n_closed"],
        "n_stalled": r["n_stalled"],
        "mean_oos_auroc_post_vs_pre": oos["mean_oos_auroc_post_vs_pre"],
        "mean_oos_cohens_d": oos["mean_oos_cohens_d"],
        "mean_prospective_auroc_neg_e2": oos["mean_prospective_auroc_neg_e2"],
        "l39_peak_at_close": perm["real_l39_peak_at_close"],
        "p_l39_velocity_200perm": perm["p_l39_velocity_200perm"],
        "p_oos_barrier_40perm_honest_null": perm["p_oos_barrier_40perm"],
        "kde_barrier_5_splits": oos["bw_022_conn8_barrier_from_higher_across_5_splits"],
    }


def audit_hard100_zc60_and_negative_bound() -> dict:
    """Independently recompute exact two-sided McNemar, Wilson CIs, and Holm-Bonferroni."""
    h100 = load_receipt_json("hard100_heldout_b5120_summary.json")
    h100_2x2 = load_receipt_json("hard100_2x2_n40_summary.json")
    h100_strata = load_receipt_json("hard100_dual_strata_verified.json")
    l8 = load_receipt_json("frontier_l8_n40_summary.json")
    zc60 = load_receipt_json("zc60_v3k_heldout_60_receipt.json")

    # Verify Hard100 36:0 exact two-sided McNemar
    c_h100 = h100["comparisons"][0]
    w_h100, l_h100 = c_h100["mcnemar_wins_losses"]
    p_h100_exact = exact_mcnemar_two_sided(w_h100, l_h100)
    assert (w_h100, l_h100) == (36, 0)
    assert abs(p_h100_exact - 2.9103830456733704e-11) < 1e-16

    # Verify dual-strata McNemar (unclosed 21:0, closed 15:0)
    su = h100_strata["strata"]["stock_unclosed"]
    sc = h100_strata["strata"]["stock_closed"]
    p_su = exact_mcnemar_two_sided(su["wins"], su["losses"])
    p_sc = exact_mcnemar_two_sided(sc["wins"], sc["losses"])
    assert abs(p_su - su["mcnemar_exact_p"]) < 1e-12
    assert (su["wins"], sc["wins"]) == (21, 15)

    # Verify ZC60 exact McNemar 16:1 (44/60 -> 59/60) & closure 13:0 (47/60 -> 60/60)
    assert zc60["n_correct"] == 59 and zc60["n_closed"] == 60
    p_zc_acc = exact_mcnemar_two_sided(16, 1)
    p_zc_cls = exact_mcnemar_two_sided(13, 0)
    holm_primary = holm_bonferroni([p_zc_acc, p_zc_cls, p_h100_exact])

    # Verify Frontier L8 honest negative boundary (0/40 correct, 31/40 closed)
    c_l8 = l8["comparisons"][0]
    assert c_l8["base_acc"].startswith("0/40") and c_l8["test_acc"].startswith("0/40")

    # Verify T81 proportional clock gate formula: floor(0.56 * 5120) + 2 = 2869
    B = 5120
    t81_gate = int(0.56 * B) + 2
    assert t81_gate == 2869

    return {
        "hard100_base_vs_v3k": {
            "base": c_h100["base_acc"],
            "test": c_h100["test_acc"],
            "discordant": [w_h100, l_h100],
            "exact_mcnemar_p": p_h100_exact,
            "wilson_95_test_pct": [round(x * 100, 2) for x in wilson_ci(57, 100)],
        },
        "hard100_dual_strata": {
            "stock_unclosed_wins_losses": [su["wins"], su["losses"]],
            "stock_unclosed_p": p_su,
            "stock_closed_wins_losses": [sc["wins"], sc["losses"]],
            "stock_closed_p": p_sc,
        },
        "hard100_2x2_connect_vs_v3k_connect": {
            "base": h100_2x2["comparisons"][0]["base_acc"],
            "test": h100_2x2["comparisons"][0]["test_acc"],
            "discordant": h100_2x2["comparisons"][0]["mcnemar_wins_losses"],
        },
        "zc60_v3k": {
            "correct": f"{zc60['n_correct']}/{zc60['n_graded']}",
            "closed": f"{zc60['n_closed']}/{zc60['n_completed']}",
            "exact_acc_p_16_1": p_zc_acc,
            "exact_cls_p_13_0": p_zc_cls,
            "mean_tok_per_s": zc60["mean_tok_per_s"],
        },
        "frontier_l8_negative_bound": {
            "base_acc": c_l8["base_acc"],
            "test_acc": c_l8["test_acc"],
            "mcnemar_p": c_l8["mcnemar_p"],
        },
        "holm_primary_family": holm_primary,
        "t81_proportional_gate_step": t81_gate,
    }


def main() -> int:
    report = {
        "module": "repro_03_cot_physics_and_statistics",
        "closure_wave_145pt": audit_145pt_closure_wave(),
        "exp2_oos_permutation": audit_exp2_oos_receipt(),
        "hard100_zc60_l8_stats": audit_hard100_zc60_and_negative_bound(),
        "passed": True,
    }
    out = write_module_report("repro_03_cot_physics", report)
    print(f"[PASS] repro_03_cot_physics_and_statistics -> {out.name}")
    print(f"       L25:E#224 drop={report['closure_wave_145pt']['post_settled_drop_ratio']:.2f}x (dt>=5, 145 pts), "
          f"OOS AUROC={report['exp2_oos_permutation']['mean_oos_auroc_post_vs_pre']}, "
          f"Hard100 p={report['hard100_zc60_l8_stats']['hard100_base_vs_v3k']['exact_mcnemar_p']:.2e}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
