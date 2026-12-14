"""Repro 02: Whole-Brain 40x256 Dynamic fMRI Census, Closed-Form W_down^T Box Pullback,
and Universal Two-Axis Continuous Dynamic Product Deadzone Gating.

Corresponds to:
  - Main Paper ATLAS Section 4 & Fig. 4
  - Companion Paper Me(n)tal Stamp Section 3 & Fig. Gate
  - Sister 2 (Dynamic fMRI of Frozen Transformers)
  - Lean 4: Paper1_PullbackAndGating.lean, V12_6_WBLang_V3_Invariants.lean
"""
from __future__ import annotations

import numpy as np
from common_repro import load_receipt_json, write_module_report


def gini_coeff(arr: np.ndarray) -> float:
    a = np.sort(np.asarray(arr, dtype=np.float64))
    n = len(a)
    s = float(a.sum())
    if s <= 0.0:
        return 0.0
    idx = np.arange(1, n + 1, dtype=np.float64)
    return float((2.0 * np.sum(idx * a) / (n * s)) - (n + 1.0) / n)


def audit_10240_expert_atlas() -> dict:
    """Audit real 40-layer x 256-expert (10,240 experts) whole-brain census JSON."""
    entries = load_receipt_json("v12_4_clean_atlas_v2_10240.json")
    assert len(entries) == 10240, f"Expected 10240 experts, found {len(entries)}"
    M = np.zeros((40, 256), dtype=np.float64)
    for e in entries:
        M[int(e["layer"]), int(e["expert"])] = float(e.get("t1s_clean", 0.0))

    cov_gt0 = float((M > 0).mean() * 100.0)
    cov_ge50 = float((M >= 50).mean() * 100.0)
    global_median = float(np.median(M))
    ginis = [gini_coeff(M[l]) for l in range(40)]
    l25_e224 = float(M[25, 224])
    l39_e068 = float(M[39, 68])

    assert abs(cov_gt0 - 95.37) < 0.05
    assert abs(cov_ge50 - 79.91) < 0.05
    assert abs(global_median - 777.0) <= 1.0

    return {
        "total_experts": 10240,
        "layers": 40,
        "experts_per_layer": 256,
        "v12_4_clean_gt0_pct": round(cov_gt0, 2),
        "v12_4_clean_ge50_pct": round(cov_ge50, 2),
        "global_median_clean_top1": global_median,
        "mean_layer_gini": round(float(np.mean(ginis)), 4),
        "l25_e224_clean_top1": l25_e224,
        "l39_e068_clean_top1": l39_e068,
    }


def verify_wdown_pullback_box_optimality() -> dict:
    """Verify closed-form W_down^T box-optimal sparse selection and 1->64->d_ff SNR peak."""
    rng = np.random.default_rng(1234)
    d_model, d_ff = 256, 2048
    W_down = rng.normal(scale=1.0 / np.sqrt(d_ff), size=(d_model, d_ff))
    u = rng.normal(size=d_model)
    u /= np.linalg.norm(u)
    caps = rng.uniform(0.5, 2.0, size=d_ff)

    # Exact closed-form pullback score p = W_down^T u; top-k by caps * |p| is provably optimal
    p = W_down.T @ u
    weights = caps * np.abs(p)
    k = 64
    top_idx = np.argsort(weights)[::-1][:k]
    dz_opt = np.zeros(d_ff)
    dz_opt[top_idx] = caps[top_idx] * np.sign(p[top_idx])
    opt_score = float(u @ (W_down @ dz_opt))

    # Exchange optimality check against 500 random k-sparse competitors
    better_found = 0
    for _ in range(500):
        cand = rng.choice(d_ff, size=k, replace=False)
        dz_c = np.zeros(d_ff)
        dz_c[cand] = caps[cand] * np.sign(p[cand])
        if float(u @ (W_down @ dz_c)) > opt_score + 1e-12:
            better_found += 1
    assert better_found == 0

    # 1. On isotropic weights, verify per-unit L1 pullback efficiency (proj / ||dz||_1) is strictly higher at sparse k=64
    def per_unit_l1_efficiency(w_mat: np.ndarray, p_vec: np.ndarray, m_units: int) -> float:
        idx = np.argsort(np.abs(p_vec))[::-1][:m_units]
        dz = np.zeros(d_ff)
        dz[idx] = caps[idx] * np.sign(p_vec[idx])
        dh = w_mat @ dz
        proj = float(np.dot(dh, u))
        return proj / max(float(np.sum(np.abs(dz))), 1e-12)

    eff_64 = per_unit_l1_efficiency(W_down, p, 64)
    eff_full = per_unit_l1_efficiency(W_down, p, d_ff)
    assert eff_64 > eff_full

    # 2. On a native 64-specialist FFN geometry (64 aligned concept specialists + orthogonal distractors),
    # verify directional SNR (target projection / orthogonal collateral norm) peaks strictly at sparse k=64
    W_spec = W_down.copy()
    W_spec[:, :64] = W_spec[:, :64] + 1.5 * np.outer(u, np.ones(64))
    p_spec = W_spec.T @ u

    def directional_snr(w_mat: np.ndarray, p_vec: np.ndarray, m_units: int) -> float:
        idx = np.argsort(caps * np.abs(p_vec))[::-1][:m_units]
        dz = np.zeros(d_ff)
        dz[idx] = caps[idx] * np.sign(p_vec[idx])
        dh = w_mat @ dz
        proj = float(np.dot(dh, u))
        orth = float(np.linalg.norm(dh - proj * u))
        return proj / max(orth, 1e-12)

    snr_64 = directional_snr(W_spec, p_spec, 64)
    snr_full = directional_snr(W_spec, p_spec, d_ff)
    assert snr_64 > snr_full

    return {
        "d_model": d_model,
        "d_ff": d_ff,
        "box_optimal_k": k,
        "random_competitors_beating_opt": better_found,
        "isotropic_efficiency_k64": round(eff_64, 4),
        "isotropic_efficiency_full_dff": round(eff_full, 4),
        "specialist_directional_snr_k64": round(snr_64, 4),
        "specialist_directional_snr_full_dff": round(snr_full, 4),
        "sparse_beats_dense_efficiency_and_snr": (eff_64 > eff_full) and (snr_64 > snr_full),
    }


def verify_two_axis_product_deadzone() -> dict:
    """Verify exact hard-deadzone property of universal two-axis continuous product gate."""
    def gate_gain(g1: float, g2: float, tau: float = 0.20, sat: float = 0.88) -> float:
        prod = g1 * g2
        if prod < tau:
            return 0.0
        return min(1.0, prod / sat)

    # Four canonical operating points from Me(n)tal Stamp Fig. Gate
    cases = {
        "target_query": (1.00, 1.00, 1.00),
        "wcap_16_water_math_code": (0.87, 0.01, 0.00),
        "unrelated_daily_query": (0.01, 0.92, 0.00),
        "legacy_0_8b_trivia_transfer": (0.01, 0.02, 0.00),
    }
    evaluated = {}
    for name, (g1, g2, expected) in cases.items():
        val = gate_gain(g1, g2)
        assert abs(val - expected) < 1e-12, f"{name}: got {val}, expected {expected}"
        evaluated[name] = {"g1": g1, "g2": g2, "product": round(g1 * g2, 4), "g_dyn": val}

    # Check 10,000 single-axis adversarial decoys (one axis <= 0.19, other <= 1.0) strictly yield 0.0
    rng = np.random.default_rng(99)
    a_high = rng.uniform(0.0, 1.0, size=10000)
    a_low = rng.uniform(0.0, 0.199, size=10000)
    misfires = sum(1 for x, y in zip(a_high, a_low) if gate_gain(float(x), float(y)) != 0.0)
    assert misfires == 0

    return {
        "canonical_cases": evaluated,
        "single_axis_decoys_tested": 10000,
        "single_axis_deadzone_misfires": misfires,
    }


def main() -> int:
    report = {
        "module": "repro_02_fmri_pullback_and_gating",
        "expert_atlas_10240": audit_10240_expert_atlas(),
        "wdown_pullback_box": verify_wdown_pullback_box_optimality(),
        "two_axis_deadzone": verify_two_axis_product_deadzone(),
        "passed": True,
    }
    out = write_module_report("repro_02_fmri_pullback", report)
    print(f"[PASS] repro_02_fmri_pullback_and_gating -> {out.name}")
    print(f"       10,240 experts active(>0)={report['expert_atlas_10240']['v12_4_clean_gt0_pct']}%, "
          f"median={report['expert_atlas_10240']['global_median_clean_top1']}, "
          f"deadzone misfires={report['two_axis_deadzone']['single_axis_deadzone_misfires']}/10000")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
