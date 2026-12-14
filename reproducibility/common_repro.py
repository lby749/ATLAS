"""Shared zero-hardcoded-path utilities and exact statistical helpers for ATLAS reproduction scripts."""
from __future__ import annotations

import json
import math
import pathlib
from typing import Any


def get_release_root() -> pathlib.Path:
    """Resolve the release package root relative to this module."""
    return pathlib.Path(__file__).resolve().parent.parent


def get_receipts_dir() -> pathlib.Path:
    return get_release_root() / "reproducibility" / "data_receipts"


def get_audit_dir() -> pathlib.Path:
    d = get_release_root() / "audit"
    d.mkdir(parents=True, exist_ok=True)
    return d


def load_receipt_json(rel_name: str) -> Any:
    p = get_receipts_dir() / rel_name
    if not p.exists():
        raise FileNotFoundError(f"Missing bundled receipt: {p}")
    return json.loads(p.read_text(encoding="utf-8"))


def exact_mcnemar_two_sided(b: int, c: int) -> float:
    """Exact two-sided binomial sign test on discordant pairs (b, c)."""
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def wilson_ci(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    """95% Wilson score confidence interval (proportions in [0, 1])."""
    if n <= 0:
        return (0.0, 0.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def holm_bonferroni(p_values: list[float]) -> list[float]:
    """Exact Holm-Bonferroni step-down adjusted p-values preserving original order."""
    m = len(p_values)
    indexed = sorted(enumerate(p_values), key=lambda kv: kv[1])
    adjusted = [0.0] * m
    running_max = 0.0
    for rank, (orig_idx, p) in enumerate(indexed):
        val = min(1.0, p * (m - rank))
        running_max = max(running_max, val)
        adjusted[orig_idx] = running_max
    return adjusted


def write_module_report(name: str, payload: dict[str, Any]) -> pathlib.Path:
    out = get_audit_dir() / f"{name}_report.json"
    out.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    return out
