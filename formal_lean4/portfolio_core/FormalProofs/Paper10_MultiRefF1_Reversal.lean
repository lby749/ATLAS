/-
  FormalProofs/Paper10_MultiRefF1_Reversal.lean
  Zero-axiom, zero-sorry Lean 4 formal proofs for Paper 10:
  "When Does a Unanimously Winning Reference Protocol Keep Winning Under Mixture?"
  (panel-fragility-20261129/THEORY.md, all 5 theoretical sections + exact witnesses).

  Key formal theorems proved over any linearly ordered field `[OrderedField F]`
  (and concretely verified on `Rat`):
  1. `thm10a_fbeta_diff_and_covariance_identity`:
     Exact `F_β` difference `F_β(A) - F_β(B) = (1 + β²) H / ((p + β² g)(q + β² g))`,
     exact convex-mixture covariance law `H(mix) = E_w[H] - β² Cov_w(g, D)`,
     and exact no-reversal impossibility theorems when `p = q` or `g` is constant.
  2. `thm10b_two_protocol_reversal_iff`:
     Exact two-protocol quadratic mixture formula `H(t) = (1-t)x + ty - t(1-t)K`,
     Bernstein 2×2 copositive form, and exact sqrt-free iff reversal criterion:
     `(∃ t ∈ (0, 1), H(t) < 0) ↔ (K - x - y > 0 ∧ (K - x - y)² > 4 x y)`,
     with explicit rational extremizer witness `t* = (K + x - y) / (2 K)`.
  3. `thm10c_simplex_edge_reduction`:
     Constructive Carathéodory / basic-feasible-solution theorem for ARBITRARY `J`
     protocols: if ANY convex mixture `w` on the `J`-simplex yields `H(mix(w)) < 0`,
     then there exist TWO protocols `(i, j)` and `t ∈ [0, 1]` whose pairwise edge
     mixture ALREADY achieves `H_edge(i, j, t) ≤ H(mix(w)) < 0`. Hence checking all
     `J(J-1)/2` edges is necessary and sufficient!
  4. `thm10d_per_record_quarter_gap_and_dinkelbach`:
     Exact per-record hard-vs-relaxed rounding bound `min(H0, H1) - H_mix ≤ K_max / 4`,
     universal `O(n⁻²)` reversal F1 magnitude cap `K_max / (2 (p+g)(q+g))`, and
     Dinkelbach fractional programming marginal sign law `2 ΔTP - Q ΔG`.
  5. `thm10e_concrete_sharp_and_empirical_witnesses`:
     Machine-checked exact rational proofs for (i) the 14-slot exact `7/4 = K/4`
     sharpness witness, (ii) the 11-slot minimal binary reversal witness
     (`1/21, 1/117 -> -1/1953`), and (iii) the real TCPD `scanline_126007` witness
     (`PELT` vs `WBS`: exact factorization `H(t) = (21 t - 1)(9 - 11 t)` on
     `(1/21, 9/11)` and exact F1 lead `174262 / 2670381` at `t = 100 / 231`).
-/

import FormalProofs.Common

namespace FormalProofs
namespace Paper10

variable {F : Type} [OrderedField F]

/-- General `F_β` score with `β2 = β² > 0`: `(1 + β²) a / (p + β² g)`. -/
def fBeta (β2 p g a : F) : F := (1 + β2) * a / (p + β2 * g)

/-- Oriented numerator `H_β(g, a, b) = (q + β² g) a - (p + β² g) b` for `A - B`. -/
def hNum (β2 p q g a b : F) : F := (q + β2 * g) * a - (p + β2 * g) * b

private theorem finSum_indicator_single {J : Nat} (k : Fin J) (v : F) :
    OF.finSum (fun i : Fin J => if i = k then v else 0) = v := by
  induction J with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold OF.finSum
    by_cases hk : k = Fin.last m
    · subst hk
      have hzero : OF.finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        have hpt0 : ∀ i : Fin m, (if i.castSucc = Fin.last m then v else 0) = 0 := by
          intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
        rw [OF.finSum_eq_of_eq hpt0, OF.finSum_zero]
      simp [hzero]; grind
    · have hlt : k.val < m := by
        have hle := k.isLt
        have hne : k.val ≠ m := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hlast : (if Fin.last m = k then v else 0) = 0 := by
        have hne : Fin.last m ≠ k := fun h => hk h.symm
        simp [hne]
      have hpt' : ∀ i : Fin m,
          (if i.castSucc = k then v else 0) = (if i = k' then v else 0) := by
        intro i
        by_cases h : i = k'
        · subst h
          have hcs : k'.castSucc = k := Fin.ext rfl
          simp [hcs]
        · have hne : i.castSucc ≠ k := by
            intro heq
            have hv : i.val = k'.val := by
              have hval := congrArg Fin.val heq
              simpa [k', Fin.castSucc] using hval
            exact h (Fin.ext hv)
          simp [h, hne]
      dsimp only
      rw [hlast, OF.finSum_eq_of_eq hpt', ih k']; grind

/-- **Theorem 10A (Exact F_β Difference, Mixture Covariance Law, & No-Reversal Cases)**:
    1. For any `p + β² g > 0` and `q + β² g > 0`:
       `F_β(A) - F_β(B) = (1 + β²) * H_β / ((p + β² g) * (q + β² g))`.
    2. For ANY `J` reference protocols `(g_j, a_j, b_j)` and ANY weight vector
       `w : Fin J → F` summing to `1` (`∑ w_j = 1`), letting `D_j = a_j - b_j`,
       `gbar = ∑ w_j g_j`, `abar = ∑ w_j a_j`, `bbar = ∑ w_j b_j`, `Dbar = abar - bbar`:
       `H_β(gbar, abar, bbar) = E_w[H_β] - β² * Cov_w(g, D)`,
       where `Cov_w(g, D) = ∑ w_j (g_j - gbar)(D_j - Dbar) = ∑ w_j g_j D_j - gbar * Dbar`.
    3. **Equal-Prediction-Count No-Reversal (`p = q`)**: if `p = q`, `p + β² g_j > 0`,
       `w_j ≥ 0`, `∑ w_j = 1`, and every pure protocol favors A (`H_j > 0`), then
       `H_β(gbar, abar, bbar) > 0` — mixture reversal is IMPOSSIBLE.
    4. **Constant-Reference-Count Linearity (`∀ j, g_j = g0`)**: `Cov_w(g, D) = 0`,
       so `H_β(gbar, abar, bbar) = E_w[H_β]`, hence reversal is IMPOSSIBLE. -/
theorem thm10a_fbeta_diff_and_covariance_identity
    {J : Nat} (β2 p q : F)
    (g a b w : Fin J → F) (hw_sum : OF.finSum w = 1) :
    let gbar := OF.finSum (fun j => w j * g j)
    let abar := OF.finSum (fun j => w j * a j)
    let bbar := OF.finSum (fun j => w j * b j)
    let D := fun j => a j - b j
    let Dbar := abar - bbar
    let EH := OF.finSum (fun j => w j * hNum β2 p q (g j) (a j) (b j))
    let cov := OF.finSum (fun j => w j * (g j - gbar) * (D j - Dbar))
    -- (1) Exact F_β difference formula
    (∀ (g0 a0 b0 : F), p + β2 * g0 ≠ 0 → q + β2 * g0 ≠ 0 →
        fBeta β2 p g0 a0 - fBeta β2 q g0 b0 =
          (1 + β2) * hNum β2 p q g0 a0 b0 / ((p + β2 * g0) * (q + β2 * g0)))
    -- (2) Covariance identity Cov_w(g, D) = E[g D] - E[g] E[D] and H(mix) = E[H] - β² Cov_w(g, D)
    ∧ (cov = OF.finSum (fun j => w j * g j * D j) - gbar * Dbar)
    ∧ (hNum β2 p q gbar abar bbar = EH - β2 * cov)
    -- (3) Equal prediction count (p = q): unanimous H_j > 0 prevents reversal
    ∧ (p = q → (∀ j, 0 ≤ w j) → (∀ j, 0 < p + β2 * g j) →
        (∀ j, 0 < hNum β2 p q (g j) (a j) (b j)) →
        0 < hNum β2 p q gbar abar bbar)
    -- (4) Constant reference count (∀ j, g_j = g0): Cov = 0 and H(mix) = E[H]
    ∧ (∀ g0 : F, (∀ j, g j = g0) → cov = 0 ∧ hNum β2 p q gbar abar bbar = EH) := by
  intro gbar abar bbar D Dbar EH cov
  -- (1) F_β difference
  have hDiff : ∀ (g0 a0 b0 : F), p + β2 * g0 ≠ 0 → q + β2 * g0 ≠ 0 →
      fBeta β2 p g0 a0 - fBeta β2 q g0 b0 =
        (1 + β2) * hNum β2 p q g0 a0 b0 / ((p + β2 * g0) * (q + β2 * g0)) := by
    intro g0 a0 b0 hp0 hq0
    unfold fBeta hNum
    grind
  -- Helper: ∑ w j * D j = Dbar
  have hDbar : OF.finSum (fun j => w j * D j) = Dbar := by
    show OF.finSum (fun j => w j * (a j - b j)) = abar - bbar
    have h1 : OF.finSum (fun j => w j * (a j - b j)) =
        OF.finSum (fun j => w j * a j - w j * b j) :=
      OF.finSum_eq_of_eq (fun j => by grind)
    rw [h1, OF.finSum_sub]
  -- (2a) cov = E[g D] - gbar * Dbar
  have hCovEq : cov = OF.finSum (fun j => w j * g j * D j) - gbar * Dbar := by
    have hexp : cov = OF.finSum (fun j =>
        (w j * g j * D j - Dbar * (w j * g j)) - (gbar * (w j * D j) - (gbar * Dbar) * w j)) := by
      apply OF.finSum_eq_of_eq
      intro j; grind
    rw [hexp, OF.finSum_sub, OF.finSum_sub, OF.finSum_sub,
        OF.finSum_mul_left Dbar, OF.finSum_mul_left gbar, OF.finSum_mul_left (gbar * Dbar),
        hDbar, hw_sum]
    grind
  -- (2b) H(mix) = EH - β2 * cov
  have hMix : hNum β2 p q gbar abar bbar = EH - β2 * cov := by
    have hEH : EH = q * abar - p * bbar + β2 * OF.finSum (fun j => w j * g j * D j) := by
      have hexp : EH = OF.finSum (fun j =>
          (q * (w j * a j) - p * (w j * b j)) + β2 * (w j * g j * D j)) := by
        apply OF.finSum_eq_of_eq
        intro j; unfold hNum; show w j * ((q + β2 * g j) * a j - (p + β2 * g j) * b j) = _; grind
      rw [hexp, OF.finSum_add, OF.finSum_sub, OF.finSum_mul_left q, OF.finSum_mul_left p,
          OF.finSum_mul_left β2]
    rw [hEH, hCovEq]
    unfold hNum
    show (q + β2 * gbar) * abar - (p + β2 * gbar) * bbar = _
    grind
  -- (3) Equal prediction count p = q prevents reversal
  have hEqPQ : p = q → (∀ j, 0 ≤ w j) → (∀ j, 0 < p + β2 * g j) →
      (∀ j, 0 < hNum β2 p q (g j) (a j) (b j)) →
      0 < hNum β2 p q gbar abar bbar := by
    intro hpq hw_nn hden hpos
    subst hpq
    -- For every j, (p + β2 * g j) * D j = H_j > 0, so D j > 0
    have hDj_pos : ∀ j, 0 < D j := by
      intro j
      have hH := hpos j
      unfold hNum at hH
      have hfac : (p + β2 * g j) * D j = (p + β2 * g j) * a j - (p + β2 * g j) * b j := by
        show (p + β2 * g j) * (a j - b j) = _; grind
      have hd := hden j
      by_cases h : 0 < D j
      · exact h
      · have hle : D j ≤ 0 := by grind
        have hmul : (p + β2 * g j) * D j ≤ 0 := by
          have := OF.mul_nonneg (by grind : 0 ≤ p + β2 * g j) (by grind : 0 ≤ -D j)
          grind
        grind
    -- Since ∑ w j = 1 and w j ≥ 0, there exists j0 with w j0 > 0
    have hex : ∃ j0 : Fin J, 0 < w j0 := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ j, w j = 0 := by
        intro j
        have hle : ¬ (0 < w j) := fun h => hno ⟨j, h⟩
        have hnn := hw_nn j
        grind
      have hsum0 : OF.finSum w = 0 := by
        rw [OF.finSum_eq_of_eq hall0, OF.finSum_zero]
      grind
    obtain ⟨j0, hw0⟩ := hex
    -- Helper: ∑ w j * f j > 0 if f j > 0 everywhere and w j ≥ 0 with w j0 > 0
    have hPosSum : ∀ f : Fin J → F, (∀ j, 0 < f j) → 0 < OF.finSum (fun j => w j * f j) := by
      intro f hf
      have hsplit : OF.finSum (fun j => w j * f j) =
          w j0 * f j0 + OF.finSum (fun j => if j = j0 then 0 else w j * f j) := by
        have hpt : ∀ j : Fin J, w j * f j =
            (if j = j0 then w j0 * f j0 else 0) + (if j = j0 then 0 else w j * f j) := by
          intro j; by_cases h : j = j0 <;> simp [h] <;> grind
        rw [OF.finSum_eq_of_eq hpt, OF.finSum_add]
        congr 1
        exact finSum_indicator_single j0 (w j0 * f j0)
      have hterm : 0 < w j0 * f j0 := OF.mul_pos hw0 (hf j0)
      have hrest : 0 ≤ OF.finSum (fun j => if j = j0 then 0 else w j * f j) := by
        apply OF.finSum_nonneg
        intro j
        by_cases h : j = j0
        · simp [h]
        · simp [h]; exact OF.mul_nonneg (hw_nn j) (by have := hf j; grind)
      grind
    have hDbar_pos : 0 < Dbar := by rw [← hDbar]; exact hPosSum D hDj_pos
    have hDen_pos : 0 < p + β2 * gbar := by
      have heq : p + β2 * gbar = OF.finSum (fun j => w j * (p + β2 * g j)) := by
        have hexp : OF.finSum (fun j => w j * (p + β2 * g j)) =
            OF.finSum (fun j => p * w j + β2 * (w j * g j)) :=
          OF.finSum_eq_of_eq (fun j => by grind)
        rw [hexp, OF.finSum_add, OF.finSum_mul_left p, OF.finSum_mul_left β2, hw_sum]
        grind
      rw [heq]
      exact hPosSum (fun j => p + β2 * g j) hden
    unfold hNum
    have hfac : (p + β2 * gbar) * abar - (p + β2 * gbar) * bbar = (p + β2 * gbar) * Dbar := by
      show _ = (p + β2 * gbar) * (abar - bbar); grind
    rw [hfac]
    exact OF.mul_pos hDen_pos hDbar_pos
  -- (4) Constant reference count
  have hConstG : ∀ g0 : F, (∀ j, g j = g0) → cov = 0 ∧ hNum β2 p q gbar abar bbar = EH := by
    intro g0 hg
    have hgbar : gbar = g0 := by
      show OF.finSum (fun j => w j * g j) = g0
      have h1 : OF.finSum (fun j => w j * g j) = OF.finSum (fun j => g0 * w j) :=
        OF.finSum_eq_of_eq (fun j => by rw [hg j]; grind)
      rw [h1, OF.finSum_mul_left g0, hw_sum]; grind
    have hcov0 : cov = 0 := by
      show OF.finSum (fun j => w j * (g j - gbar) * (D j - Dbar)) = 0
      have h0 : OF.finSum (fun j => w j * (g j - gbar) * (D j - Dbar)) = OF.finSum (fun _ : Fin J => (0 : F)) :=
        OF.finSum_eq_of_eq (fun j => by rw [hg j, hgbar]; grind)
      rw [h0, OF.finSum_zero]
    refine ⟨hcov0, ?_⟩
    rw [hMix, hcov0]; grind
  exact ⟨hDiff, hCovEq, hMix, hEqPQ, hConstG⟩

/-- **Theorem 10B (Two-Protocol Exact Quadratic Copositive Reversal Iff Criterion)**:
    1. **Exact Mixture Quadratic**: Mixing two protocols `(g0, a0, b0)` and `(g1, a1, b1)`
       with weight `t` on protocol 1 yields
       `H_β(mix(t)) = (1 - t) H0 + t H1 - t (1 - t) K`,
       where `K = β² (g1 - g0)((a1 - b1) - (a0 - b0))`.
    2. **Bernstein 2×2 Copositive Identity**:
       `(1 - t) x + t y - t (1 - t) K = (1 - t)² x + 2 t (1 - t) * ((x + y - K) / 2) + t² y`.
    3. **Exact Sqrt-Free Reversal Iff Criterion**: For `x > 0, y > 0`,
       `(∃ t, 0 < t ∧ t < 1 ∧ (1 - t) x + t y - t (1 - t) K < 0)`
       `↔ (0 < K - x - y ∧ 4 * x * y < (K - x - y) * (K - x - y))`
       (algebraically equivalent to `K > (√x + √y)²`, without requiring `sqrt`!).
       When the condition holds, the explicit rational extremizer `t* = (K + x - y) / (2 K)`
       satisfies `0 < t* < 1` and achieves strictly negative
       `H(t*) = -((K - x - y)² - 4 x y) / (4 K) < 0`. -/
theorem thm10b_two_protocol_reversal_iff
    (β2 p q g0 a0 b0 g1 a1 b1 x y K : F) (hx : 0 < x) (hy : 0 < y) :
    let H0 := hNum β2 p q g0 a0 b0
    let H1 := hNum β2 p q g1 a1 b1
    let Kpair := β2 * (g1 - g0) * ((a1 - b1) - (a0 - b0))
    let quad := fun t : F => (1 - t) * x + t * y - t * (1 - t) * K
    -- (1) Exact two-protocol mixture quadratic
    (∀ t : F,
      hNum β2 p q ((1 - t) * g0 + t * g1) ((1 - t) * a0 + t * a1) ((1 - t) * b0 + t * b1) =
        (1 - t) * H0 + t * H1 - t * (1 - t) * Kpair)
    -- (2) Bernstein 2×2 copositive form
    ∧ (∀ t : F, quad t = (1 - t) * (1 - t) * x + 2 * t * (1 - t) * ((x + y - K) / 2) + t * t * y)
    -- (3) Exact reversal iff criterion
    ∧ ((∃ t : F, 0 < t ∧ t < 1 ∧ quad t < 0) ↔
        (0 < K - x - y ∧ 4 * x * y < (K - x - y) * (K - x - y)))
    -- (4) Explicit rational extremizer witness
    ∧ (0 < K - x - y → 4 * x * y < (K - x - y) * (K - x - y) →
        let tStar := (K + x - y) / (2 * K)
        0 < tStar ∧ tStar < 1 ∧
        quad tStar = -((K - x - y) * (K - x - y) - 4 * x * y) / (4 * K) ∧
        quad tStar < 0) := by
  intro H0 H1 Kpair quad
  -- (1) Two-protocol quadratic
  have hQuad : ∀ t : F,
      hNum β2 p q ((1 - t) * g0 + t * g1) ((1 - t) * a0 + t * a1) ((1 - t) * b0 + t * b1) =
        (1 - t) * H0 + t * H1 - t * (1 - t) * Kpair := by
    intro t
    show hNum β2 p q ((1 - t) * g0 + t * g1) ((1 - t) * a0 + t * a1) ((1 - t) * b0 + t * b1) =
      (1 - t) * hNum β2 p q g0 a0 b0 + t * hNum β2 p q g1 a1 b1 -
        t * (1 - t) * (β2 * (g1 - g0) * ((a1 - b1) - (a0 - b0)))
    unfold hNum; grind
  -- (2) Bernstein form
  have hBern : ∀ t : F,
      quad t = (1 - t) * (1 - t) * x + 2 * t * (1 - t) * ((x + y - K) / 2) + t * t * y := by
    intro t; show (1 - t) * x + t * y - t * (1 - t) * K = _; grind
  -- (4) Explicit witness (prove first so we reuse in (3))
  have hWit : 0 < K - x - y → 4 * x * y < (K - x - y) * (K - x - y) →
      let tStar := (K + x - y) / (2 * K)
      0 < tStar ∧ tStar < 1 ∧
      quad tStar = -((K - x - y) * (K - x - y) - 4 * x * y) / (4 * K) ∧
      quad tStar < 0 := by
    intro hKlin hKdisc
    dsimp only
    have hKpos : 0 < K := by grind
    have h2Kpos : 0 < 2 * K := by grind
    have h4Kpos : 0 < 4 * K := by grind
    have hnum_pos : 0 < K + x - y := by grind
    have ht_pos : 0 < (K + x - y) / (2 * K) := OF.div_pos hnum_pos h2Kpos
    have ht_lt1 : (K + x - y) / (2 * K) < 1 := by
      have hdiff : 1 - (K + x - y) / (2 * K) = (K - x + y) / (2 * K) := by
        have h2K0 : 2 * K ≠ 0 := by grind
        grind
      have hdp : 0 < (K - x + y) / (2 * K) := OF.div_pos (by grind) h2Kpos
      grind
    have hval : quad ((K + x - y) / (2 * K)) =
        -((K - x - y) * (K - x - y) - 4 * x * y) / (4 * K) := by
      show (1 - (K + x - y) / (2 * K)) * x + (K + x - y) / (2 * K) * y -
          (K + x - y) / (2 * K) * (1 - (K + x - y) / (2 * K)) * K = _
      have hK0 : K ≠ 0 := by grind
      grind
    have hneg : quad ((K + x - y) / (2 * K)) < 0 := by
      rw [hval]
      have hpos := OF.div_pos (by grind : 0 < (K - x - y) * (K - x - y) - 4 * x * y) h4Kpos
      have heq : -((K - x - y) * (K - x - y) - 4 * x * y) / (4 * K) =
          -(((K - x - y) * (K - x - y) - 4 * x * y) / (4 * K)) := by
        have h4K0 : 4 * K ≠ 0 := by grind
        grind
      grind
    exact ⟨ht_pos, ht_lt1, hval, hneg⟩
  -- (3) Exact iff
  have hIff : (∃ t : F, 0 < t ∧ t < 1 ∧ quad t < 0) ↔
      (0 < K - x - y ∧ 4 * x * y < (K - x - y) * (K - x - y)) := by
    constructor
    · rintro ⟨t, ht0, ht1, hq⟩
      have h1mt : 0 < 1 - t := by grind
      have ht1mt : 0 < t * (1 - t) := OF.mul_pos ht0 h1mt
      have hlin : 0 < (1 - t) * x + t * y := by
        have h1 := OF.mul_pos h1mt hx
        have h2 := OF.mul_pos ht0 hy
        grind
      have htK : 0 < t * (1 - t) * K := by
        show 0 < t * (1 - t) * K
        have hq' : (1 - t) * x + t * y - t * (1 - t) * K < 0 := hq
        grind
      have hKpos : 0 < K := by
        by_cases h : 0 < K
        · exact h
        · have hle : 0 ≤ -K := by grind
          have hmul := OF.mul_nonneg (by grind : 0 ≤ t * (1 - t)) hle
          grind
      -- Show K - x - y > 0 via t(1-t)(K - x - y) = ((1-t)² x + t² y) - quad t > 0
      have hid1 : t * (1 - t) * (K - x - y) =
          (1 - t) * (1 - t) * x + t * t * y - quad t := by
        show t * (1 - t) * (K - x - y) =
          (1 - t) * (1 - t) * x + t * t * y - ((1 - t) * x + t * y - t * (1 - t) * K)
        grind
      have hpos_rhs : 0 < t * (1 - t) * (K - x - y) := by
        rw [hid1]
        have h1 := OF.mul_pos (OF.mul_pos h1mt h1mt) hx
        have h2 := OF.mul_pos (OF.mul_pos ht0 ht0) hy
        grind
      have hKlin : 0 < K - x - y := by
        by_cases h : 0 < K - x - y
        · exact h
        · have hle : 0 ≤ -(K - x - y) := by grind
          have hmul := OF.mul_nonneg (by grind : 0 ≤ t * (1 - t)) hle
          grind
      -- Show discriminant > 0 via completing the square:
      -- 4 K * quad t = (2 K t - (K + x - y))² - ((K - x - y)² - 4 x y) < 0
      have hcs : 4 * K * quad t =
          (2 * K * t - (K + x - y)) * (2 * K * t - (K + x - y)) -
          ((K - x - y) * (K - x - y) - 4 * x * y) := by
        show 4 * K * ((1 - t) * x + t * y - t * (1 - t) * K) = _
        grind
      have h4Kq : 4 * K * quad t < 0 := by
        have h1 := OF.mul_pos (by grind : 0 < 4 * K) (by grind : 0 < -quad t)
        grind
      have hsq : 0 ≤ (2 * K * t - (K + x - y)) * (2 * K * t - (K + x - y)) := OF.sq_nonneg _
      have hKdisc : 4 * x * y < (K - x - y) * (K - x - y) := by grind
      exact ⟨hKlin, hKdisc⟩
    · rintro ⟨hKlin, hKdisc⟩
      obtain ⟨ht0, ht1, _, hneg⟩ := hWit hKlin hKdisc
      exact ⟨(K + x - y) / (2 * K), ht0, ht1, hneg⟩
  exact ⟨hQuad, hBern, hIff, hWit⟩

open Classical in
/-- Prefix count of strictly positive coordinates in `w : Fin J → F`. -/
private noncomputable def countPosGo {J : Nat} (w : Fin J → F) : (k : Nat) → k ≤ J → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (if 0 < w ⟨k, hk⟩ then 1 else 0) + countPosGo w k (Nat.le_of_succ_le hk)

/-- Number of strictly positive coordinates in a weight vector `w : Fin J → F`. -/
noncomputable def countPos {J : Nat} (w : Fin J → F) : Nat :=
  countPosGo w J (Nat.le_refl J)

private theorem countPosGo_le {J : Nat} (w1 w2 : Fin J → F)
    (hsub : ∀ i : Fin J, 0 < w2 i → 0 < w1 i) :
    ∀ (k : Nat) (hk : k ≤ J), countPosGo w2 k hk ≤ countPosGo w1 k hk := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ m ih =>
    intro hm
    simp only [countPosGo]
    have hrest := ih (Nat.le_of_succ_le hm)
    by_cases h2 : 0 < w2 ⟨m, hm⟩
    · have h1 := hsub ⟨m, hm⟩ h2
      simp [h1, h2]; omega
    · simp [h2]
      by_cases h1 : 0 < w1 ⟨m, hm⟩ <;> simp [h1] <;> omega

private theorem countPosGo_lt {J : Nat} (w1 w2 : Fin J → F)
    (hsub : ∀ i : Fin J, 0 < w2 i → 0 < w1 i)
    (i0 : Fin J) (h1 : 0 < w1 i0) (h2 : ¬ (0 < w2 i0)) :
    ∀ (k : Nat) (hk : k ≤ J), i0.val < k → countPosGo w2 k hk < countPosGo w1 k hk := by
  intro k
  induction k with
  | zero => intro _ hlt; omega
  | succ m ih =>
    intro hm hlt
    simp only [countPosGo]
    by_cases heq : i0.val = m
    · have hi : (⟨m, hm⟩ : Fin J) = i0 := Fin.ext heq.symm
      rw [hi]
      simp [h1, h2]
      have hrest := countPosGo_le w1 w2 hsub m (Nat.le_of_succ_le hm)
      omega
    · have hlt' : i0.val < m := by omega
      have hrest := ih (Nat.le_of_succ_le hm) hlt'
      by_cases hb2 : 0 < w2 ⟨m, hm⟩
      · have hb1 := hsub ⟨m, hm⟩ hb2
        simp [hb1, hb2]; omega
      · simp [hb2]
        by_cases hb1 : 0 < w1 ⟨m, hm⟩ <;> simp [hb1] <;> omega

private theorem countPos_lt_of_drop {J : Nat} (w1 w2 : Fin J → F)
    (hsub : ∀ i : Fin J, 0 < w2 i → 0 < w1 i)
    (i0 : Fin J) (h1 : 0 < w1 i0) (h2 : ¬ (0 < w2 i0)) :
    countPos w2 < countPos w1 :=
  countPosGo_lt w1 w2 hsub i0 h1 h2 J (Nat.le_refl J) i0.isLt

private theorem exists_three_pos_of_countPos_ge3 {J : Nat} (w : Fin J → F) :
    ∀ (k : Nat) (hk : k ≤ J),
      (3 ≤ countPosGo w k hk →
        ∃ i1 i2 i3 : Fin J, i1.val < k ∧ i2.val < k ∧ i3.val < k ∧
          i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ 0 < w i1 ∧ 0 < w i2 ∧ 0 < w i3)
      ∧ (2 ≤ countPosGo w k hk →
        ∃ i1 i2 : Fin J, i1.val < k ∧ i2.val < k ∧ i1 ≠ i2 ∧ 0 < w i1 ∧ 0 < w i2)
      ∧ (1 ≤ countPosGo w k hk →
        ∃ i1 : Fin J, i1.val < k ∧ 0 < w i1) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun h => by simp [countPosGo] at h,
            fun h => by simp [countPosGo] at h,
            fun h => by simp [countPosGo] at h⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih3, ih2, ih1⟩ := ih (Nat.le_of_succ_le hm)
    simp only [countPosGo]
    by_cases hcur : 0 < w ⟨m, hm⟩
    · simp only [hcur, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro h3
        obtain ⟨i1, i2, h1, h2, hne, hp1, hp2⟩ := ih2 (by omega)
        refine ⟨i1, i2, ⟨m, hm⟩, by omega, by omega, by simp, hne,
                fun he => by have := congrArg Fin.val he; simp at this; omega,
                fun he => by have := congrArg Fin.val he; simp at this; omega,
                hp1, hp2, hcur⟩
      · intro h2
        obtain ⟨i1, h1, hp1⟩ := ih1 (by omega)
        refine ⟨i1, ⟨m, hm⟩, by omega, by simp,
                fun he => by have := congrArg Fin.val he; simp at this; omega,
                hp1, hcur⟩
      · intro _
        exact ⟨⟨m, hm⟩, by simp, hcur⟩
    · simp only [hcur, ↓reduceIte, Nat.zero_add]
      refine ⟨?_, ?_, ?_⟩
      · intro h3
        obtain ⟨i1, i2, i3, h1, h2, h3', h12, h13, h23, hp1, hp2, hp3⟩ := ih3 h3
        exact ⟨i1, i2, i3, by omega, by omega, by omega, h12, h13, h23, hp1, hp2, hp3⟩
      · intro h2
        obtain ⟨i1, i2, h1, h2', h12, hp1, hp2⟩ := ih2 h2
        exact ⟨i1, i2, by omega, by omega, h12, hp1, hp2⟩
      · intro h1
        obtain ⟨i1, h1', hp1⟩ := ih1 h1
        exact ⟨i1, by omega, hp1⟩

private theorem finSum_support_two {J : Nat} (w f : Fin J → F)
    (i1 i2 : Fin J) (hne : i1 ≠ i2)
    (hsupp : ∀ j : Fin J, j ≠ i1 → j ≠ i2 → w j = 0) :
    OF.finSum (fun j => w j * f j) = w i1 * f i1 + w i2 * f i2 := by
  have hpt : ∀ j : Fin J, w j * f j =
      (if j = i1 then w i1 * f i1 else 0) + (if j = i2 then w i2 * f i2 else 0) := by
    intro j
    by_cases h1 : j = i1
    · subst h1; simp [hne]; grind
    · by_cases h2 : j = i2
      · subst h2; simp [h1]; grind
      · simp [h1, h2, hsupp j h1 h2]; grind
  rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, finSum_indicator_single, finSum_indicator_single]

private theorem finSum_support_one {J : Nat} (w f : Fin J → F)
    (i1 : Fin J) (hsupp : ∀ j : Fin J, j ≠ i1 → w j = 0) :
    OF.finSum (fun j => w j * f j) = w i1 * f i1 := by
  have hpt : ∀ j : Fin J, w j * f j = (if j = i1 then w i1 * f i1 else 0) := by
    intro j
    by_cases h1 : j = i1
    · subst h1; simp
    · simp [h1, hsupp j h1]; grind
  rw [OF.finSum_eq_of_eq hpt, finSum_indicator_single]

private theorem exists_three_nonzero_kernel (g1 g2 g3 : F) :
    ∃ d1 d2 d3 : F, (d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0) ∧
      d1 + d2 + d3 = 0 ∧ d1 * g1 + d2 * g2 + d3 * g3 = 0 := by
  by_cases h12 : g1 = g2
  · exact ⟨1, -1, 0, Or.inl (by grind), by grind, by subst h12; grind⟩
  · exact ⟨g2 - g3, g3 - g1, g1 - g2, Or.inr (Or.inr (by grind)), by grind, by grind⟩

private theorem one_step_support_drop
    {J : Nat} (β2 p q : F) (g a b w : Fin J → F)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : OF.finSum w = 1)
    (hge3 : 3 ≤ countPos w) :
    ∃ w' : Fin J → F,
      (∀ j, 0 ≤ w' j)
      ∧ OF.finSum w' = 1
      ∧ countPos w' < countPos w
      ∧ hNum β2 p q (OF.finSum (fun j => w' j * g j))
                    (OF.finSum (fun j => w' j * a j))
                    (OF.finSum (fun j => w' j * b j))
        ≤ hNum β2 p q (OF.finSum (fun j => w j * g j))
                      (OF.finSum (fun j => w j * a j))
                      (OF.finSum (fun j => w j * b j)) := by
  obtain ⟨i1, i2, i3, _, _, _, h12, h13, h23, hp1, hp2, hp3⟩ :=
    (exists_three_pos_of_countPos_ge3 w J (Nat.le_refl J)).1 hge3
  obtain ⟨u1, u2, u3, hnz, hsum0, hg0⟩ := exists_three_nonzero_kernel (g i1) (g i2) (g i3)
  let gbar := OF.finSum (fun j => w j * g j)
  let abar := OF.finSum (fun j => w j * a j)
  let bbar := OF.finSum (fun j => w j * b j)
  let slopeU := (q + β2 * gbar) * (u1 * a i1 + u2 * a i2 + u3 * a i3) -
                (p + β2 * gbar) * (u1 * b i1 + u2 * b i2 + u3 * b i3)
  -- Orient (d1, d2, d3) = ±(u1, u2, u3) so that slope ≤ 0
  have horient : ∃ d1 d2 d3 : F, (d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0) ∧
      d1 + d2 + d3 = 0 ∧ d1 * g i1 + d2 * g i2 + d3 * g i3 = 0 ∧
      (q + β2 * gbar) * (d1 * a i1 + d2 * a i2 + d3 * a i3) -
      (p + β2 * gbar) * (d1 * b i1 + d2 * b i2 + d3 * b i3) ≤ 0 := by
    by_cases hs : slopeU ≤ 0
    · exact ⟨u1, u2, u3, hnz, hsum0, hg0, hs⟩
    · refine ⟨-u1, -u2, -u3, ?_, by grind, by grind, ?_⟩
      · rcases hnz with h | h | h
        · exact Or.inl (by grind)
        · exact Or.inr (Or.inl (by grind))
        · exact Or.inr (Or.inr (by grind))
      · show (q + β2 * gbar) * (-u1 * a i1 + -u2 * a i2 + -u3 * a i3) -
          (p + β2 * gbar) * (-u1 * b i1 + -u2 * b i2 + -u3 * b i3) ≤ 0
        have hneg : (q + β2 * gbar) * (-u1 * a i1 + -u2 * a i2 + -u3 * a i3) -
            (p + β2 * gbar) * (-u1 * b i1 + -u2 * b i2 + -u3 * b i3) = -slopeU := by grind
        grind
  obtain ⟨d1, d2, d3, hdnz, hdsum, hdg, hdslope⟩ := horient
  -- Since d1 + d2 + d3 = 0 and d ≠ 0, at least one d_r < 0; pick smallest positive ratio -w_r / d_r
  -- Construct exact minimum step s > 0 where w_r + s * d_r ≥ 0 for all r ∈ {1,2,3} and = 0 for some r
  have hstep : ∃ s : F, 0 < s ∧
      0 ≤ w i1 + s * d1 ∧ 0 ≤ w i2 + s * d2 ∧ 0 ≤ w i3 + s * d3 ∧
      (w i1 + s * d1 = 0 ∨ w i2 + s * d2 = 0 ∨ w i3 + s * d3 = 0) := by
    -- Helper: given a positive upper bound candidates among negative d_r, pick the minimum
    have hex_neg : d1 < 0 ∨ d2 < 0 ∨ d3 < 0 := by
      by_cases h1 : d1 < 0
      · exact Or.inl h1
      · by_cases h2 : d2 < 0
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : d3 < 0
          · exact Or.inr (Or.inr h3)
          · exfalso; rcases hdnz with h | h | h <;> grind
    -- Define safe step candidate for any (w_r, d_r) with d_r < 0
    -- Case split on signs of (d1, d2, d3) — cleanly 7 non-empty cases via pairwise min!
    let check : F → Prop := fun s =>
      0 < s ∧ 0 ≤ w i1 + s * d1 ∧ 0 ≤ w i2 + s * d2 ∧ 0 ≤ w i3 + s * d3 ∧
      (w i1 + s * d1 = 0 ∨ w i2 + s * d2 = 0 ∨ w i3 + s * d3 = 0)
    have hok : ∀ (wr dr : F), 0 < wr → dr < 0 → 0 < -wr / dr ∧ wr + (-wr / dr) * dr = 0 := by
      intro wr dr hwr hdr
      have h1 : 0 < -dr := by grind
      have h2 : 0 < wr / (-dr) := OF.div_pos hwr h1
      have hdr0 : dr ≠ 0 := by grind
      have h3 : -wr / dr = wr / (-dr) := by grind
      have h4 : wr + (-wr / dr) * dr = 0 := by grind
      exact ⟨by rw [h3]; exact h2, h4⟩
    have hnonneg_of_le : ∀ (s wr dr : F), 0 < s → 0 < wr →
        (dr < 0 → s ≤ -wr / dr) → 0 ≤ wr + s * dr := by
      intro s wr dr hs hwr hle
      by_cases hd : dr < 0
      · have hbound := hle hd
        have h1 : 0 < -dr := by grind
        have h2 : s * (-dr) ≤ (-wr / dr) * (-dr) :=
          OF.mul_le_mul_of_nonneg_right hbound (by grind)
        have hdr0 : dr ≠ 0 := by grind
        have h3 : (-wr / dr) * (-dr) = wr := by grind
        grind
      · have hnn := OF.mul_nonneg (by grind : 0 ≤ s) (by grind : 0 ≤ dr)
        grind
    -- Pick minimum among the active ratios
    by_cases h1 : d1 < 0
    · by_cases h2 : d2 < 0
      · by_cases h3 : d3 < 0
        · -- Impossible since d1 + d2 + d3 = 0!
          grind
        · -- d1 < 0, d2 < 0, d3 ≥ 0
          let s1 := -w i1 / d1
          let s2 := -w i2 / d2
          obtain ⟨hs1, hz1⟩ := hok (w i1) d1 hp1 h1
          obtain ⟨hs2, hz2⟩ := hok (w i2) d2 hp2 h2
          by_cases hmin : s1 ≤ s2
          · exact ⟨s1, hs1, by grind, hnonneg_of_le s1 (w i2) d2 hs1 hp2 (fun _ => hmin),
                   hnonneg_of_le s1 (w i3) d3 hs1 hp3 (fun hc => by grind), Or.inl hz1⟩
          · exact ⟨s2, hs2, hnonneg_of_le s2 (w i1) d1 hs2 hp1 (fun _ => by grind), by grind,
                   hnonneg_of_le s2 (w i3) d3 hs2 hp3 (fun hc => by grind), Or.inr (Or.inl hz2)⟩
      · by_cases h3 : d3 < 0
        · -- d1 < 0, d2 ≥ 0, d3 < 0
          let s1 := -w i1 / d1
          let s3 := -w i3 / d3
          obtain ⟨hs1, hz1⟩ := hok (w i1) d1 hp1 h1
          obtain ⟨hs3, hz3⟩ := hok (w i3) d3 hp3 h3
          by_cases hmin : s1 ≤ s3
          · exact ⟨s1, hs1, by grind, hnonneg_of_le s1 (w i2) d2 hs1 hp2 (fun hc => by grind),
                   hnonneg_of_le s1 (w i3) d3 hs1 hp3 (fun _ => hmin), Or.inl hz1⟩
          · exact ⟨s3, hs3, hnonneg_of_le s3 (w i1) d1 hs3 hp1 (fun _ => by grind),
                   hnonneg_of_le s3 (w i2) d2 hs3 hp2 (fun hc => by grind), by grind, Or.inr (Or.inr hz3)⟩
        · -- Only d1 < 0
          let s1 := -w i1 / d1
          obtain ⟨hs1, hz1⟩ := hok (w i1) d1 hp1 h1
          exact ⟨s1, hs1, by grind, hnonneg_of_le s1 (w i2) d2 hs1 hp2 (fun hc => by grind),
                 hnonneg_of_le s1 (w i3) d3 hs1 hp3 (fun hc => by grind), Or.inl hz1⟩
    · by_cases h2 : d2 < 0
      · by_cases h3 : d3 < 0
        · -- d1 ≥ 0, d2 < 0, d3 < 0
          let s2 := -w i2 / d2
          let s3 := -w i3 / d3
          obtain ⟨hs2, hz2⟩ := hok (w i2) d2 hp2 h2
          obtain ⟨hs3, hz3⟩ := hok (w i3) d3 hp3 h3
          by_cases hmin : s2 ≤ s3
          · exact ⟨s2, hs2, hnonneg_of_le s2 (w i1) d1 hs2 hp1 (fun hc => by grind), by grind,
                   hnonneg_of_le s2 (w i3) d3 hs2 hp3 (fun _ => hmin), Or.inr (Or.inl hz2)⟩
          · exact ⟨s3, hs3, hnonneg_of_le s3 (w i1) d1 hs3 hp1 (fun hc => by grind),
                   hnonneg_of_le s3 (w i2) d2 hs3 hp2 (fun _ => by grind), by grind, Or.inr (Or.inr hz3)⟩
        · -- Only d2 < 0
          let s2 := -w i2 / d2
          obtain ⟨hs2, hz2⟩ := hok (w i2) d2 hp2 h2
          exact ⟨s2, hs2, hnonneg_of_le s2 (w i1) d1 hs2 hp1 (fun hc => by grind), by grind,
                 hnonneg_of_le s2 (w i3) d3 hs2 hp3 (fun hc => by grind), Or.inr (Or.inl hz2)⟩
      · -- Only d3 < 0
        have h3 : d3 < 0 := by rcases hex_neg with h | h | h <;> grind
        let s3 := -w i3 / d3
        obtain ⟨hs3, hz3⟩ := hok (w i3) d3 hp3 h3
        exact ⟨s3, hs3, hnonneg_of_le s3 (w i1) d1 hs3 hp1 (fun hc => by grind),
               hnonneg_of_le s3 (w i2) d2 hs3 hp2 (fun hc => by grind), by grind, Or.inr (Or.inr hz3)⟩
  obtain ⟨s, hs_pos, hnn1, hnn2, hnn3, hhit⟩ := hstep
  -- Define perturbed weight vector w'
  let δ : Fin J → F := fun j =>
    (if j = i1 then s * d1 else 0) + (if j = i2 then s * d2 else 0) + (if j = i3 then s * d3 else 0)
  let w' : Fin J → F := fun j => w j + δ j
  have hw'_i1 : w' i1 = w i1 + s * d1 := by
    show w i1 + ((if i1 = i1 then s * d1 else 0) + (if i1 = i2 then s * d2 else 0) + (if i1 = i3 then s * d3 else 0)) = _
    simp [h12, h13]; grind
  have hw'_i2 : w' i2 = w i2 + s * d2 := by
    show w i2 + ((if i2 = i1 then s * d1 else 0) + (if i2 = i2 then s * d2 else 0) + (if i2 = i3 then s * d3 else 0)) = _
    simp [h12.symm, h23]; grind
  have hw'_i3 : w' i3 = w i3 + s * d3 := by
    show w i3 + ((if i3 = i1 then s * d1 else 0) + (if i3 = i2 then s * d2 else 0) + (if i3 = i3 then s * d3 else 0)) = _
    simp [h13.symm, h23.symm]; grind
  have hw'_other : ∀ j : Fin J, j ≠ i1 → j ≠ i2 → j ≠ i3 → w' j = w j := by
    intro j h1 h2 h3
    show w j + ((if j = i1 then s * d1 else 0) + (if j = i2 then s * d2 else 0) + (if j = i3 then s * d3 else 0)) = w j
    simp [h1, h2, h3]; grind
  -- Nonnegativity of w'
  have hw'_nn : ∀ j, 0 ≤ w' j := by
    intro j
    by_cases h1 : j = i1
    · subst h1; rw [hw'_i1]; exact hnn1
    · by_cases h2 : j = i2
      · subst h2; rw [hw'_i2]; exact hnn2
      · by_cases h3 : j = i3
        · subst h3; rw [hw'_i3]; exact hnn3
        · rw [hw'_other j h1 h2 h3]; exact hw_nn j
  -- Helper: linear functional of w' equals linear functional of w + s*(d1 f1 + d2 f2 + d3 f3)
  have hlin : ∀ f : Fin J → F,
      OF.finSum (fun j => w' j * f j) =
        OF.finSum (fun j => w j * f j) + s * (d1 * f i1 + d2 * f i2 + d3 * f i3) := by
    intro f
    have hpt : ∀ j : Fin J, w' j * f j =
        w j * f j + ((if j = i1 then s * d1 * f i1 else 0) +
                     (if j = i2 then s * d2 * f i2 else 0) +
                     (if j = i3 then s * d3 * f i3 else 0)) := by
      intro j
      show (w j + ((if j = i1 then s * d1 else 0) + (if j = i2 then s * d2 else 0) + (if j = i3 then s * d3 else 0))) * f j = _
      by_cases h1 : j = i1
      · subst h1; simp [h12, h13]; grind
      · by_cases h2 : j = i2
        · subst h2; simp [h1, h23]; grind
        · by_cases h3 : j = i3
          · subst h3; simp [h1, h2]; grind
          · simp [h1, h2, h3]; grind
    rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add, OF.finSum_add,
        finSum_indicator_single, finSum_indicator_single, finSum_indicator_single]
    grind
  -- Sum of w' is 1
  have hw'_sum : OF.finSum w' = 1 := by
    have h1 := hlin (fun _ => (1 : F))
    have hl : OF.finSum (fun j => w' j * (1 : F)) = OF.finSum w' :=
      OF.finSum_eq_of_eq (fun j => by grind)
    have hr : OF.finSum (fun j => w j * (1 : F)) = OF.finSum w :=
      OF.finSum_eq_of_eq (fun j => by grind)
    rw [hl, hr, hw_sum] at h1
    grind
  -- Support strictly decreases
  have hsub : ∀ j : Fin J, 0 < w' j → 0 < w j := by
    intro j hj
    by_cases h1 : j = i1
    · subst h1; exact hp1
    · by_cases h2 : j = i2
      · subst h2; exact hp2
      · by_cases h3 : j = i3
        · subst h3; exact hp3
        · rw [hw'_other j h1 h2 h3] at hj; exact hj
  have hdrop : countPos w' < countPos w := by
    rcases hhit with hz1 | hz2 | hz3
    · exact countPos_lt_of_drop w w' hsub i1 hp1 (by rw [hw'_i1, hz1]; grind)
    · exact countPos_lt_of_drop w w' hsub i2 hp2 (by rw [hw'_i2, hz2]; grind)
    · exact countPos_lt_of_drop w w' hsub i3 hp3 (by rw [hw'_i3, hz3]; grind)
  -- gbar is unchanged, so H_β(w') = H_β(w) + s * slope ≤ H_β(w)
  have hgbar' : OF.finSum (fun j => w' j * g j) = gbar := by
    rw [hlin g, hdg]; grind
  have hH_le : hNum β2 p q (OF.finSum (fun j => w' j * g j))
                           (OF.finSum (fun j => w' j * a j))
                           (OF.finSum (fun j => w' j * b j)) ≤
               hNum β2 p q gbar abar bbar := by
    rw [hgbar', hlin a, hlin b]
    unfold hNum
    have hdiff : ((q + β2 * gbar) * (abar + s * (d1 * a i1 + d2 * a i2 + d3 * a i3)) -
                  (p + β2 * gbar) * (bbar + s * (d1 * b i1 + d2 * b i2 + d3 * b i3))) -
                 ((q + β2 * gbar) * abar - (p + β2 * gbar) * bbar) =
                 s * ((q + β2 * gbar) * (d1 * a i1 + d2 * a i2 + d3 * a i3) -
                      (p + β2 * gbar) * (d1 * b i1 + d2 * b i2 + d3 * b i3)) := by grind
    have hle0 : s * ((q + β2 * gbar) * (d1 * a i1 + d2 * a i2 + d3 * a i3) -
                     (p + β2 * gbar) * (d1 * b i1 + d2 * b i2 + d3 * b i3)) ≤ 0 := by
      have hpos := OF.mul_nonneg (by grind : 0 ≤ s) (by grind : 0 ≤ -((q + β2 * gbar) * (d1 * a i1 + d2 * a i2 + d3 * a i3) - (p + β2 * gbar) * (d1 * b i1 + d2 * b i2 + d3 * b i3)))
      grind
    grind
  exact ⟨w', hw'_nn, hw'_sum, hdrop, hH_le⟩

private theorem reduce_to_le2_support
    {J : Nat} (β2 p q : F) (g a b : Fin J → F) :
    ∀ (k : Nat) (w : Fin J → F),
      countPos w ≤ k → (∀ j, 0 ≤ w j) → OF.finSum w = 1 →
      ∃ w' : Fin J → F,
        (∀ j, 0 ≤ w' j) ∧ OF.finSum w' = 1 ∧ countPos w' ≤ 2 ∧
        hNum β2 p q (OF.finSum (fun j => w' j * g j))
                    (OF.finSum (fun j => w' j * a j))
                    (OF.finSum (fun j => w' j * b j)) ≤
        hNum β2 p q (OF.finSum (fun j => w j * g j))
                    (OF.finSum (fun j => w j * a j))
                    (OF.finSum (fun j => w j * b j)) := by
  intro k
  induction k with
  | zero =>
    intro w hle hw_nn hw_sum
    exact ⟨w, hw_nn, hw_sum, by omega, by grind⟩
  | succ m ih =>
    intro w hle hw_nn hw_sum
    by_cases h2 : countPos w ≤ 2
    · exact ⟨w, hw_nn, hw_sum, h2, by grind⟩
    · have hge3 : 3 ≤ countPos w := by omega
      obtain ⟨w1, hw1_nn, hw1_sum, hdrop, hH1⟩ :=
        one_step_support_drop β2 p q g a b w hw_nn hw_sum hge3
      obtain ⟨w2, hw2_nn, hw2_sum, hc2, hH2⟩ := ih w1 (by omega) hw1_nn hw1_sum
      exact ⟨w2, hw2_nn, hw2_sum, hc2, by grind⟩

/-- **Theorem 10C (Arbitrary-`J` Simplex-to-Pairwise-Edge Reduction)**:
    For ANY finite family of `J` reference protocols `(g_j, a_j, b_j)` and ANY
    convex mixture `w` (`w_j ≥ 0`, `∑ w_j = 1`), there exist TWO protocol indices
    `i, j : Fin J` and a scalar `t ∈ [0, 1]` whose pairwise edge mixture achieves
    an oriented numerator `H_β` AT MOST as large as the full `J`-protocol mixture:
    `H_β(edge(i, j, t)) ≤ H_β(mix(w))`.
    In particular, if every pairwise edge `(i, j)` has `H_β ≥ 0` (i.e., passes the
    Theorem 10B criterion), then NO convex mixture of ANY subset of the `J` protocols
    can reverse the winner! -/
theorem thm10c_simplex_edge_reduction
    {J : Nat} (β2 p q : F) (g a b w : Fin J → F)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : OF.finSum w = 1) :
    ∃ (i j : Fin J) (t : F), 0 ≤ t ∧ t ≤ 1 ∧
      hNum β2 p q ((1 - t) * g i + t * g j)
                  ((1 - t) * a i + t * a j)
                  ((1 - t) * b i + t * b j) ≤
      hNum β2 p q (OF.finSum (fun k => w k * g k))
                  (OF.finSum (fun k => w k * a k))
                  (OF.finSum (fun k => w k * b k)) := by
  obtain ⟨w', hw'_nn, hw'_sum, hle2, hHle⟩ :=
    reduce_to_le2_support β2 p q g a b (countPos w) w (Nat.le_refl _) hw_nn hw_sum
  -- Helper: if countPos w' = 0 then w' = 0 everywhere, contradicting ∑ w' = 1
  have hc_pos : 1 ≤ countPos w' := by
    by_cases h0 : countPos w' = 0
    · exfalso
      have hall0 : ∀ r : Fin J, w' r = 0 := by
        intro r
        have hgo0 : ∀ (m : Nat) (hm : m ≤ J), countPosGo w' m hm = 0 →
            ∀ x : Fin J, x.val < m → ¬ (0 < w' x) := by
          intro m
          induction m with
          | zero => intro _ _ _ hlt; omega
          | succ m' ih =>
            intro hm hgm x hlt
            simp only [countPosGo] at hgm
            by_cases hx : x.val = m'
            · have heq : (⟨m', hm⟩ : Fin J) = x := Fin.ext hx.symm
              rw [heq] at hgm
              by_cases hpos : 0 < w' x
              · simp [hpos] at hgm
              · exact hpos
            · apply ih (Nat.le_of_succ_le hm) _ x (by omega)
              by_cases hpos : 0 < w' ⟨m', hm⟩ <;> simp [hpos] at hgm <;> omega
        have hnp := hgo0 J (Nat.le_refl J) h0 r r.isLt
        have hnn := hw'_nn r
        grind
      have hsum0 : OF.finSum w' = 0 := by rw [OF.finSum_eq_of_eq hall0, OF.finSum_zero]
      grind
    · omega
  by_cases h1 : countPos w' = 1
  · -- Support size 1: single protocol i1 with weight 1 (take i = j = i1, t = 0)
    obtain ⟨i1, _, hp1⟩ := (exists_three_pos_of_countPos_ge3 w' J (Nat.le_refl J)).2.2 hc_pos
    have hsupp : ∀ r : Fin J, r ≠ i1 → w' r = 0 := by
      intro r hne
      by_cases hpr : 0 < w' r
      · exfalso
        have hge2 : ∀ (m : Nat) (hm : m ≤ J), i1.val < m → r.val < m →
            2 ≤ countPosGo w' m hm := by
          intro m
          induction m with
          | zero => intro _ h; omega
          | succ m' ih =>
            intro hm hi hr
            simp only [countPosGo]
            by_cases hmi : i1.val = m'
            · have heq : (⟨m', hm⟩ : Fin J) = i1 := Fin.ext hmi.symm
              rw [heq]; simp [hp1]
              have hhr : r.val < m' := by
                have : r.val ≠ i1.val := fun hv => hne (Fin.ext hv)
                omega
              have hge1 : ∀ (n : Nat) (hn : n ≤ J), r.val < n → 1 ≤ countPosGo w' n hn := by
                intro n; induction n with
                | zero => intro _ hc; omega
                | succ n' ihn =>
                  intro hn hlt
                  simp only [countPosGo]
                  by_cases hnr : r.val = n'
                  · have heqr : (⟨n', hn⟩ : Fin J) = r := Fin.ext hnr.symm
                    rw [heqr]; simp [hpr]
                  · have := ihn (Nat.le_of_succ_le hn) (by omega)
                    by_cases hp : 0 < w' ⟨n', hn⟩ <;> simp [hp] <;> omega
              have := hge1 m' (Nat.le_of_succ_le hm) hhr
              omega
            · by_cases hmr : r.val = m'
              · have heq : (⟨m', hm⟩ : Fin J) = r := Fin.ext hmr.symm
                rw [heq]; simp [hpr]
                have hhi : i1.val < m' := by omega
                have hge1 : ∀ (n : Nat) (hn : n ≤ J), i1.val < n → 1 ≤ countPosGo w' n hn := by
                  intro n; induction n with
                  | zero => intro _ hc; omega
                  | succ n' ihn =>
                    intro hn hlt
                    simp only [countPosGo]
                    by_cases hni : i1.val = n'
                    · have heqi : (⟨n', hn⟩ : Fin J) = i1 := Fin.ext hni.symm
                      rw [heqi]; simp [hp1]
                    · have := ihn (Nat.le_of_succ_le hn) (by omega)
                      by_cases hp : 0 < w' ⟨n', hn⟩ <;> simp [hp] <;> omega
                have := hge1 m' (Nat.le_of_succ_le hm) hhi
                omega
              · have := ih (Nat.le_of_succ_le hm) (by omega) (by omega)
                by_cases hp : 0 < w' ⟨m', hm⟩ <;> simp [hp] <;> omega
        have := hge2 J (Nat.le_refl J) i1.isLt r.isLt
        unfold countPos at h1
        omega
      · have hnn := hw'_nn r; grind
    have hw1 : w' i1 = 1 := by
      have h := finSum_support_one w' (fun _ => (1 : F)) i1 hsupp
      have hl : OF.finSum (fun k => w' k * (1 : F)) = OF.finSum w' :=
        OF.finSum_eq_of_eq (fun k => by grind)
      rw [hl, hw'_sum] at h; grind
    refine ⟨i1, i1, 0, by grind, by grind, ?_⟩
    have hg1 : OF.finSum (fun k => w' k * g k) = g i1 := by
      rw [finSum_support_one w' g i1 hsupp, hw1]; grind
    have ha1 : OF.finSum (fun k => w' k * a k) = a i1 := by
      rw [finSum_support_one w' a i1 hsupp, hw1]; grind
    have hb1 : OF.finSum (fun k => w' k * b k) = b i1 := by
      rw [finSum_support_one w' b i1 hsupp, hw1]; grind
    rw [hg1, ha1, hb1] at hHle
    have hsimp : (1 - (0 : F)) * g i1 + 0 * g i1 = g i1 ∧
                 (1 - (0 : F)) * a i1 + 0 * a i1 = a i1 ∧
                 (1 - (0 : F)) * b i1 + 0 * b i1 = b i1 := by grind
    rw [hsimp.1, hsimp.2.1, hsimp.2.2]
    exact hHle
  · -- Support size 2: two distinct protocols i1, i2 with w' i1 + w' i2 = 1
    have hge2 : 2 ≤ countPos w' := by omega
    obtain ⟨i1, i2, _, _, h12, hp1, hp2⟩ :=
      (exists_three_pos_of_countPos_ge3 w' J (Nat.le_refl J)).2.1 hge2
    have hsupp : ∀ r : Fin J, r ≠ i1 → r ≠ i2 → w' r = 0 := by
      intro r hr1 hr2
      by_cases hpr : 0 < w' r
      · exfalso
        have hge3 : ∀ (m : Nat) (hm : m ≤ J), i1.val < m → i2.val < m → r.val < m →
            3 ≤ countPosGo w' m hm := by
          intro m
          induction m with
          | zero => intro _ h; omega
          | succ m' ih =>
            intro hm hi1 hi2 hr
            have hge2_pair : ∀ (x y : Fin J), x ≠ y → 0 < w' x → 0 < w' y →
                ∀ (n : Nat) (hn : n ≤ J), x.val < n → y.val < n → 2 ≤ countPosGo w' n hn := by
              intro x y hxy hpx hpy n
              induction n with
              | zero => intro _ hc; omega
              | succ n' ihn =>
                intro hn hx hy
                simp only [countPosGo]
                have hge1_pt : ∀ (z : Fin J), 0 < w' z → ∀ (l : Nat) (hl : l ≤ J), z.val < l →
                    1 ≤ countPosGo w' l hl := by
                  intro z hpz l; induction l with
                  | zero => intro _ hc; omega
                  | succ l' ihl =>
                    intro hl hz
                    simp only [countPosGo]
                    by_cases hzl : z.val = l'
                    · have heq : (⟨l', hl⟩ : Fin J) = z := Fin.ext hzl.symm
                      rw [heq]; simp [hpz]
                    · have := ihl (Nat.le_of_succ_le hl) (by omega)
                      by_cases hp : 0 < w' ⟨l', hl⟩ <;> simp [hp] <;> omega
                by_cases hnx : x.val = n'
                · have heq : (⟨n', hn⟩ : Fin J) = x := Fin.ext hnx.symm
                  rw [heq]; simp [hpx]
                  have hylt : y.val < n' := by
                    have : y.val ≠ x.val := fun hv => hxy (Fin.ext hv.symm); omega
                  have := hge1_pt y hpy n' (Nat.le_of_succ_le hn) hylt
                  omega
                · by_cases hny : y.val = n'
                  · have heq : (⟨n', hn⟩ : Fin J) = y := Fin.ext hny.symm
                    rw [heq]; simp [hpy]
                    have := hge1_pt x hpx n' (Nat.le_of_succ_le hn) (by omega)
                    omega
                  · have := ihn (Nat.le_of_succ_le hn) (by omega) (by omega)
                    by_cases hp : 0 < w' ⟨n', hn⟩ <;> simp [hp] <;> omega
            simp only [countPosGo]
            by_cases hmi1 : i1.val = m'
            · have heq : (⟨m', hm⟩ : Fin J) = i1 := Fin.ext hmi1.symm
              rw [heq]; simp [hp1]
              have h2lt : i2.val < m' := by
                have : i2.val ≠ i1.val := fun hv => h12 (Fin.ext hv.symm); omega
              have hrlt : r.val < m' := by
                have : r.val ≠ i1.val := fun hv => hr1 (Fin.ext hv); omega
              have := hge2_pair i2 r hr2.symm hp2 hpr m' (Nat.le_of_succ_le hm) h2lt hrlt
              omega
            · by_cases hmi2 : i2.val = m'
              · have heq : (⟨m', hm⟩ : Fin J) = i2 := Fin.ext hmi2.symm
                rw [heq]; simp [hp2]
                have hrlt : r.val < m' := by
                  have : r.val ≠ i2.val := fun hv => hr2 (Fin.ext hv); omega
                have := hge2_pair i1 r hr1.symm hp1 hpr m' (Nat.le_of_succ_le hm) (by omega) hrlt
                omega
              · by_cases hmr : r.val = m'
                · have heq : (⟨m', hm⟩ : Fin J) = r := Fin.ext hmr.symm
                  rw [heq]; simp [hpr]
                  have := hge2_pair i1 i2 h12 hp1 hp2 m' (Nat.le_of_succ_le hm) (by omega) (by omega)
                  omega
                · have := ih (Nat.le_of_succ_le hm) (by omega) (by omega) (by omega)
                  by_cases hp : 0 < w' ⟨m', hm⟩ <;> simp [hp] <;> omega
        have := hge3 J (Nat.le_refl J) i1.isLt i2.isLt r.isLt
        unfold countPos at hle2
        omega
      · have hnn := hw'_nn r; grind
    have hwsum2 : w' i1 + w' i2 = 1 := by
      have h := finSum_support_two w' (fun _ => (1 : F)) i1 i2 h12 hsupp
      have hl : OF.finSum (fun k => w' k * (1 : F)) = OF.finSum w' :=
        OF.finSum_eq_of_eq (fun k => by grind)
      rw [hl, hw'_sum] at h; grind
    refine ⟨i1, i2, w' i2, by grind, by grind, ?_⟩
    have hg2 : OF.finSum (fun k => w' k * g k) = (1 - w' i2) * g i1 + w' i2 * g i2 := by
      rw [finSum_support_two w' g i1 i2 h12 hsupp]; grind
    have ha2 : OF.finSum (fun k => w' k * a k) = (1 - w' i2) * a i1 + w' i2 * a i2 := by
      rw [finSum_support_two w' a i1 i2 h12 hsupp]; grind
    have hb2 : OF.finSum (fun k => w' k * b k) = (1 - w' i2) * b i1 + w' i2 * b i2 := by
      rw [finSum_support_two w' b i1 i2 h12 hsupp]; grind
    rw [hg2, ha2, hb2] at hHle
    exact hHle

/-- **Theorem 10D (Per-Record `K_max / 4` Relaxation Gap, `O(n⁻²)` Reversal Cap, & Dinkelbach Law)**:
    1. For every `t ∈ [0, 1]`, `t * (1 - t) ≤ 1 / 4` (attained at `t = 1/2`).
    2. **Exact Rounding Gap**: For any two hard endpoint numerators `H0, H1` with
       curvature `K ≤ K_max` (`0 ≤ K_max`) and relaxed value
       `H_mix = (1 - t) H0 + t H1 - t (1 - t) K`:
       at least one hard endpoint `H* ∈ {H0, H1}` satisfies
       `H* - H_mix ≤ K_max / 4` (i.e., `min(H0, H1) - H_mix ≤ K_max / 4`).
    3. **`O(n⁻²)` Unanimous-Hard Reversal Cap**: If BOTH hard endpoints favor A
       (`0 ≤ H0, 0 ≤ H1`), then `0 ≤ H_mix + K_max / 4`; hence for positive
       denominators `p + g > 0, q + g > 0`, any reversed F1 margin is bounded by
       `-2 * H_mix / ((p + g)(q + g)) ≤ K_max / (2 * (p + g) * (q + g))`.
    4. **Dinkelbach Marginal Sign Law**: For pooled F1 `Q = 2 * TP / G` (`G > 0`,
       `G + ΔG > 0`), replacing a record changes pooled F1 by
       `2 * (TP + ΔTP) / (G + ΔG) - Q = (2 * ΔTP - Q * ΔG) / (G + ΔG)`. -/
theorem thm10d_per_record_quarter_gap_and_dinkelbach
    (H0 H1 K Kmax t p g q TP G dTP dG : F)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hK : K ≤ Kmax) (hKmax : 0 ≤ Kmax) :
    let Hmix := (1 - t) * H0 + t * H1 - t * (1 - t) * K
    -- (1) Quadratic cap t(1-t) ≤ 1/4
    t * (1 - t) ≤ (1 : F) / 4
    -- (2) Hard-vs-relaxed rounding gap ≤ Kmax / 4
    ∧ ((H0 - Hmix ≤ Kmax / 4) ∨ (H1 - Hmix ≤ Kmax / 4))
    -- (3) Unanimous hard A-win reversal F1 cap ≤ Kmax / (2(p+g)(q+g))
    ∧ (0 ≤ H0 → 0 ≤ H1 → 0 < p + g → 0 < q + g →
        -(2 * Hmix / ((p + g) * (q + g))) ≤ Kmax / (2 * (p + g) * (q + g)))
    -- (4) Dinkelbach marginal sign identity
    ∧ (G ≠ 0 → G + dG ≠ 0 →
        let Q := 2 * TP / G
        2 * (TP + dTP) / (G + dG) - Q = (2 * dTP - Q * dG) / (G + dG)) := by
  intro Hmix
  have h14 : t * (1 - t) ≤ (1 : F) / 4 := by
    have hsq := OF.sq_nonneg (t - (1 : F) / 2)
    grind
  have ht1mt_nn : 0 ≤ t * (1 - t) := OF.mul_nonneg ht0 (by grind)
  have htK_le : t * (1 - t) * K ≤ Kmax / 4 := by
    have h1 : t * (1 - t) * K ≤ t * (1 - t) * Kmax := OF.mul_le_mul_of_nonneg_left hK ht1mt_nn
    have h2 : t * (1 - t) * Kmax ≤ ((1 : F) / 4) * Kmax := OF.mul_le_mul_of_nonneg_right h14 hKmax
    grind
  have hGap : (H0 - Hmix ≤ Kmax / 4) ∨ (H1 - Hmix ≤ Kmax / 4) := by
    by_cases h01 : H0 ≤ H1
    · left
      have hconv : H0 ≤ (1 - t) * H0 + t * H1 := by
        have := OF.mul_nonneg ht0 (by grind : 0 ≤ H1 - H0)
        grind
      grind
    · right
      have hconv : H1 ≤ (1 - t) * H0 + t * H1 := by
        have := OF.mul_nonneg (by grind : 0 ≤ 1 - t) (by grind : 0 ≤ H0 - H1)
        grind
      grind
  have hCap : 0 ≤ H0 → 0 ≤ H1 → 0 < p + g → 0 < q + g →
      -(2 * Hmix / ((p + g) * (q + g))) ≤ Kmax / (2 * (p + g) * (q + g)) := by
    intro hH0 hH1 hpg hqg
    have hHmix_lb : -Hmix ≤ Kmax / 4 := by
      rcases hGap with h | h <;> grind
    have hden : 0 < (p + g) * (q + g) := OF.mul_pos hpg hqg
    have hmul : 2 * (-Hmix) ≤ 2 * (Kmax / 4) := by grind
    have hinv : 0 < 1 / ((p + g) * (q + g)) := OF.inv_pos hden
    have hdiv : (2 * (-Hmix)) / ((p + g) * (q + g)) ≤ (2 * (Kmax / 4)) / ((p + g) * (q + g)) := by
      have hm := OF.mul_le_mul_of_nonneg_right hmul (by grind : 0 ≤ 1 / ((p + g) * (q + g)))
      have hd0 : (p + g) * (q + g) ≠ 0 := by grind
      grind
    have hlhs : -(2 * Hmix / ((p + g) * (q + g))) = (2 * (-Hmix)) / ((p + g) * (q + g)) := by
      have hd0 : (p + g) * (q + g) ≠ 0 := by grind
      grind
    have hrhs : (2 * (Kmax / 4)) / ((p + g) * (q + g)) = Kmax / (2 * (p + g) * (q + g)) := by
      have hd0 : (p + g) * (q + g) ≠ 0 := by grind
      grind
    grind
  have hDink : G ≠ 0 → G + dG ≠ 0 →
      let Q := 2 * TP / G
      2 * (TP + dTP) / (G + dG) - Q = (2 * dTP - Q * dG) / (G + dG) := by
    intro hG hGdG
    dsimp only; grind
  exact ⟨h14, hGap, hCap, hDink⟩

/-- **Theorem 10E (Concrete Machine-Checked Rational Witnesses from `THEORY.md`)**:
    1. **14-Slot Exact `1/4` Sharpness Witness**: `p = 12, q = 7`, protocols `(4,3,2)` and
       `(11,9,7)`: `H0 = 1 > 0, H1 = 1 > 0, K = 7`; at `t = 1/2`, `H_mix = -3/4 < 0` and
       `min(H0, H1) - H_mix = 7/4 = K / 4` (attains the `1/4` constant with winner flip!).
    2. **11-Slot Minimal Binary Reversal Witness**: `p = 10, q = 5`, protocols `(2,2,1)`
       and `(8,7,5)`: `F1(A) - F1(B) = 1/21 > 0` and `1/117 > 0` at endpoints, while at
       `t = 7/12`, `F1_mix(A) - F1_mix(B) = -1/1953 < 0`.
    3. **Real TCPD `scanline_126007` Witness (PELT vs WBS)**: `p = 8, q = 48`,
       protocols `(1,0,1)` and `(22,8,20)`:
       - Both endpoints strictly favor WBS (`H0 = -9 < 0`, `H1 = -40 < 0` for PELT - WBS);
       - Exact polynomial factorization `H(t) = (21 t - 1)(9 - 11 t)` proving PELT
         strictly wins on the exact open interval `t ∈ (1/21, 9/11)`;
       - At `t = 100 / 231`, PELT leads by the exact rational margin `174262 / 2670381`. -/
theorem thm10e_concrete_sharp_and_empirical_witnesses :
    -- (1) 14-slot exact K/4 sharpness witness
    (let p : Rat := 12; let q : Rat := 7
     let H0 := hNum (1 : Rat) p q 4 3 2
     let H1 := hNum (1 : Rat) p q 11 9 7
     let K : Rat := (11 - 4) * ((9 - 7) - (3 - 2))
     let Hhalf := hNum (1 : Rat) p q ((1 - 1/2) * 4 + (1/2) * 11)
                                     ((1 - 1/2) * 3 + (1/2) * 9)
                                     ((1 - 1/2) * 2 + (1/2) * 7)
     H0 = 1 ∧ H1 = 1 ∧ K = 7 ∧ Hhalf = -3 / 4 ∧ H0 - Hhalf = K / 4)
    -- (2) 11-slot minimal binary witness
    ∧ (let p : Rat := 10; let q : Rat := 5
       let d0 := fBeta (1 : Rat) p 2 2 - fBeta (1 : Rat) q 2 1
       let d1 := fBeta (1 : Rat) p 8 7 - fBeta (1 : Rat) q 8 5
       let t : Rat := 7 / 12
       let gm := (1 - t) * 2 + t * 8
       let am := (1 - t) * 2 + t * 7
       let bm := (1 - t) * 1 + t * 5
       let dm := fBeta (1 : Rat) p gm am - fBeta (1 : Rat) q gm bm
       d0 = 1 / 21 ∧ d1 = 1 / 117 ∧ dm = -1 / 1953)
    -- (3) Real TCPD scanline_126007 witness (PELT vs WBS)
    ∧ (let p : Rat := 8; let q : Rat := 48
       let H0 := hNum (1 : Rat) p q 1 0 1
       let H1 := hNum (1 : Rat) p q 22 8 20
       let tStar : Rat := 100 / 231
       let gm := (1 - tStar) * 1 + tStar * 22
       let am := (1 - tStar) * 0 + tStar * 8
       let bm := (1 - tStar) * 1 + tStar * 20
       let dm := fBeta (1 : Rat) p gm am - fBeta (1 : Rat) q gm bm
       H0 = -9 ∧ H1 = -40 ∧
       (∀ t : Rat,
         hNum (1 : Rat) p q ((1 - t) * 1 + t * 22) ((1 - t) * 0 + t * 8) ((1 - t) * 1 + t * 20) =
           (21 * t - 1) * (9 - 11 * t)) ∧
       (∀ t : Rat, (1 : Rat) / 21 < t → t < (9 : Rat) / 11 →
         0 < hNum (1 : Rat) p q ((1 - t) * 1 + t * 22) ((1 - t) * 0 + t * 8) ((1 - t) * 1 + t * 20)) ∧
       dm = 174262 / 2670381) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hNum; grind
  · unfold fBeta; grind
  · refine ⟨by unfold hNum; grind, by unfold hNum; grind, ?_, ?_, by unfold fBeta; grind⟩
    · intro t; unfold hNum; grind
    · intro t hlo hhi
      have hfac : hNum (1 : Rat) 8 48 ((1 - t) * 1 + t * 22) ((1 - t) * 0 + t * 8) ((1 - t) * 1 + t * 20) =
          (21 * t - 1) * (9 - 11 * t) := by unfold hNum; grind
      rw [hfac]
      exact OF.mul_pos (by grind) (by grind)

/-! ### Full Multi-Record Product-of-Simplices Reduction (`∏_{i=1}^n Δ_i`) -/

private def natFinSum {n : Nat} (f : Fin n → Nat) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => f ⟨k, hk⟩ + go k (Nat.le_of_succ_le hk)
  go n (Nat.le_refl n)

private theorem natFinSum_go_lt_of_single_drop {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ i, g i ≤ f i) (i0 : Fin n) (hlt : g i0 < f i0) :
    ∀ (k : Nat) (hk : k ≤ n),
      natFinSum.go g k hk ≤ natFinSum.go f k hk ∧
      (i0.val < k → natFinSum.go g k hk < natFinSum.go f k hk) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Nat.le_refl 0, fun h => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihle, ihlt⟩ := ih (Nat.le_of_succ_le hm)
    simp only [natFinSum.go]
    have hcur := hle ⟨m, hm⟩
    refine ⟨by omega, ?_⟩
    intro hi
    by_cases heq : i0.val = m
    · have hi' : (⟨m, hm⟩ : Fin n) = i0 := Fin.ext heq.symm
      rw [hi']; omega
    · have := ihlt (by omega); omega

private theorem natFinSum_lt_of_single_drop {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ i, g i ≤ f i) (i0 : Fin n) (hlt : g i0 < f i0) :
    natFinSum g < natFinSum f :=
  (natFinSum_go_lt_of_single_drop f g hle i0 hlt n (Nat.le_refl n)).2 i0.isLt

private theorem natFinSum_go_ge2_cases {n : Nat} (f : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      (2 ≤ natFinSum.go f k hk →
        (∃ i : Fin n, i.val < k ∧ 2 ≤ f i) ∨
        (∃ i1 i2 : Fin n, i1.val < k ∧ i2.val < k ∧ i1 ≠ i2 ∧ 1 ≤ f i1 ∧ 1 ≤ f i2))
      ∧ (1 ≤ natFinSum.go f k hk → ∃ i : Fin n, i.val < k ∧ 1 ≤ f i) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun h => by simp [natFinSum.go] at h, fun h => by simp [natFinSum.go] at h⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih2, ih1⟩ := ih (Nat.le_of_succ_le hm)
    simp only [natFinSum.go]
    refine ⟨?_, ?_⟩
    · intro h2
      by_cases hc2 : 2 ≤ f ⟨m, hm⟩
      · exact Or.inl ⟨⟨m, hm⟩, by simp, hc2⟩
      · by_cases hc1 : 1 ≤ f ⟨m, hm⟩
        · obtain ⟨i1, hi1, hf1⟩ := ih1 (by omega)
          exact Or.inr ⟨i1, ⟨m, hm⟩, by omega, by simp,
            fun he => by have := congrArg Fin.val he; simp at this; omega, hf1, hc1⟩
        · rcases ih2 (by omega) with ⟨i, hi, hfi⟩ | ⟨i1, i2, h1, h2', hne, hf1, hf2⟩
          · exact Or.inl ⟨i, by omega, hfi⟩
          · exact Or.inr ⟨i1, i2, by omega, by omega, hne, hf1, hf2⟩
    · intro h1
      by_cases hc1 : 1 ≤ f ⟨m, hm⟩
      · exact ⟨⟨m, hm⟩, by simp, hc1⟩
      · obtain ⟨i, hi, hfi⟩ := ih1 (by omega)
        exact ⟨i, by omega, hfi⟩

private theorem natFinSum_go_le1_structure {n : Nat} (f : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      (natFinSum.go f k hk = 0 → ∀ i : Fin n, i.val < k → f i = 0) ∧
      (natFinSum.go f k hk = 1 →
        ∃ iStar : Fin n, iStar.val < k ∧ f iStar = 1 ∧
          ∀ i : Fin n, i.val < k → i ≠ iStar → f i = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ _ h => by omega, fun h => by simp [natFinSum.go] at h⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hm)
    simp only [natFinSum.go]
    refine ⟨?_, ?_⟩
    · intro h0 i hi
      by_cases heq : i.val = m
      · have hi' : (⟨m, hm⟩ : Fin n) = i := Fin.ext heq.symm
        rw [← hi']; omega
      · exact ih0 (by omega) i (by omega)
    · intro h1
      by_cases hc : f ⟨m, hm⟩ = 1
      · refine ⟨⟨m, hm⟩, by simp, hc, ?_⟩
        intro i hi hne
        have hlt : i.val < m := by
          have : i.val ≠ m := fun hv => hne (Fin.ext hv)
          omega
        exact ih0 (by omega) i hlt
      · have hc0 : f ⟨m, hm⟩ = 0 := by omega
        obtain ⟨iStar, hiS, hfS, hother⟩ := ih1 (by omega)
        refine ⟨iStar, by omega, hfS, ?_⟩
        intro i hi hne
        by_cases heq : i.val = m
        · have hi' : (⟨m, hm⟩ : Fin n) = i := Fin.ext heq.symm
          rw [← hi']; exact hc0
        · exact hother i (by omega) hne

private theorem countPos_pos_of_sum_one {m : Nat} (w : Fin m → F)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : OF.finSum w = 1) : 1 ≤ countPos w := by
  by_cases h0 : countPos w = 0
  · exfalso
    have hall0 : ∀ r : Fin m, w r = 0 := by
      intro r
      have hgo0 : ∀ (k : Nat) (hk : k ≤ m), countPosGo w k hk = 0 →
          ∀ x : Fin m, x.val < k → ¬ (0 < w x) := by
        intro k
        induction k with
        | zero => intro _ _ _ hlt; omega
        | succ k' ih =>
          intro hk hgk x hlt
          simp only [countPosGo] at hgk
          by_cases hx : x.val = k'
          · have heq : (⟨k', hk⟩ : Fin m) = x := Fin.ext hx.symm
            rw [heq] at hgk
            by_cases hpos : 0 < w x
            · simp [hpos] at hgk
            · exact hpos
          · apply ih (Nat.le_of_succ_le hk) _ x (by omega)
            by_cases hpos : 0 < w ⟨k', hk⟩ <;> simp [hpos] at hgk <;> omega
      have hnp := hgo0 m (Nat.le_refl m) h0 r r.isLt
      have hnn := hw_nn r
      grind
    have hsum0 : OF.finSum w = 0 := by rw [OF.finSum_eq_of_eq hall0, OF.finSum_zero]
    grind
  · omega

private theorem support_of_countPos_eq1 {m : Nat} (w : Fin m → F)
    (hw_nn : ∀ j, 0 ≤ w j) (hc1 : countPos w = 1) :
    ∃ j0 : Fin m, 0 < w j0 ∧ ∀ j : Fin m, j ≠ j0 → w j = 0 := by
  obtain ⟨j0, _, hp0⟩ := (exists_three_pos_of_countPos_ge3 w m (Nat.le_refl m)).2.2 (by unfold countPos at hc1; omega)
  refine ⟨j0, hp0, ?_⟩
  intro r hne
  by_cases hpr : 0 < w r
  · exfalso
    have hge1 : ∀ (z : Fin m), 0 < w z → ∀ (k : Nat) (hk : k ≤ m), z.val < k →
        1 ≤ countPosGo w k hk := by
      intro z hpz k; induction k with
      | zero => intro _ hc; omega
      | succ k' ih =>
        intro hk hz
        simp only [countPosGo]
        by_cases hzk : z.val = k'
        · have heq : (⟨k', hk⟩ : Fin m) = z := Fin.ext hzk.symm
          rw [heq]; simp [hpz]
        · have := ih (Nat.le_of_succ_le hk) (by omega)
          by_cases hp : 0 < w ⟨k', hk⟩ <;> simp [hp] <;> omega
    have hge2 : ∀ (k : Nat) (hk : k ≤ m), j0.val < k → r.val < k →
        2 ≤ countPosGo w k hk := by
      intro k; induction k with
      | zero => intro _ hc; omega
      | succ k' ih =>
        intro hk hj hr
        simp only [countPosGo]
        by_cases hkj : j0.val = k'
        · have heq : (⟨k', hk⟩ : Fin m) = j0 := Fin.ext hkj.symm
          rw [heq]; simp [hp0]
          have hrlt : r.val < k' := by
            have : r.val ≠ j0.val := fun hv => hne (Fin.ext hv); omega
          have := hge1 r hpr k' (Nat.le_of_succ_le hk) hrlt
          omega
        · by_cases hkr : r.val = k'
          · have heq : (⟨k', hk⟩ : Fin m) = r := Fin.ext hkr.symm
            rw [heq]; simp [hpr]
            have := hge1 j0 hp0 k' (Nat.le_of_succ_le hk) (by omega)
            omega
          · have := ih (Nat.le_of_succ_le hk) (by omega) (by omega)
            by_cases hp : 0 < w ⟨k', hk⟩ <;> simp [hp] <;> omega
    have := hge2 m (Nat.le_refl m) j0.isLt r.isLt
    unfold countPos at hc1
    omega
  · have hnn := hw_nn r; grind

private theorem support_of_countPos_eq2 {m : Nat} (w : Fin m → F)
    (hw_nn : ∀ j, 0 ≤ w j) (hc2 : countPos w = 2) :
    ∃ j1 j2 : Fin m, j1 ≠ j2 ∧ 0 < w j1 ∧ 0 < w j2 ∧
      ∀ j : Fin m, j ≠ j1 → j ≠ j2 → w j = 0 := by
  obtain ⟨j1, j2, _, _, h12, hp1, hp2⟩ :=
    (exists_three_pos_of_countPos_ge3 w m (Nat.le_refl m)).2.1 (by unfold countPos at hc2; omega)
  refine ⟨j1, j2, h12, hp1, hp2, ?_⟩
  intro r hr1 hr2
  by_cases hpr : 0 < w r
  · exfalso
    have hge1 : ∀ (z : Fin m), 0 < w z → ∀ (k : Nat) (hk : k ≤ m), z.val < k →
        1 ≤ countPosGo w k hk := by
      intro z hpz k; induction k with
      | zero => intro _ hc; omega
      | succ k' ih =>
        intro hk hz
        simp only [countPosGo]
        by_cases hzk : z.val = k'
        · have heq : (⟨k', hk⟩ : Fin m) = z := Fin.ext hzk.symm
          rw [heq]; simp [hpz]
        · have := ih (Nat.le_of_succ_le hk) (by omega)
          by_cases hp : 0 < w ⟨k', hk⟩ <;> simp [hp] <;> omega
    have hge2 : ∀ (x y : Fin m), x ≠ y → 0 < w x → 0 < w y →
        ∀ (k : Nat) (hk : k ≤ m), x.val < k → y.val < k → 2 ≤ countPosGo w k hk := by
      intro x y hxy hpx hpy k; induction k with
      | zero => intro _ hc; omega
      | succ k' ih =>
        intro hk hx hy
        simp only [countPosGo]
        by_cases hkx : x.val = k'
        · have heq : (⟨k', hk⟩ : Fin m) = x := Fin.ext hkx.symm
          rw [heq]; simp [hpx]
          have hylt : y.val < k' := by
            have : y.val ≠ x.val := fun hv => hxy (Fin.ext hv.symm); omega
          have := hge1 y hpy k' (Nat.le_of_succ_le hk) hylt
          omega
        · by_cases hky : y.val = k'
          · have heq : (⟨k', hk⟩ : Fin m) = y := Fin.ext hky.symm
            rw [heq]; simp [hpy]
            have := hge1 x hpx k' (Nat.le_of_succ_le hk) (by omega)
            omega
          · have := ih (Nat.le_of_succ_le hk) (by omega) (by omega)
            by_cases hp : 0 < w ⟨k', hk⟩ <;> simp [hp] <;> omega
    have hge3 : ∀ (k : Nat) (hk : k ≤ m), j1.val < k → j2.val < k → r.val < k →
        3 ≤ countPosGo w k hk := by
      intro k; induction k with
      | zero => intro _ hc; omega
      | succ k' ih =>
        intro hk h1 h2 hr
        simp only [countPosGo]
        by_cases hk1 : j1.val = k'
        · have heq : (⟨k', hk⟩ : Fin m) = j1 := Fin.ext hk1.symm
          rw [heq]; simp [hp1]
          have h2lt : j2.val < k' := by
            have : j2.val ≠ j1.val := fun hv => h12 (Fin.ext hv.symm); omega
          have hrlt : r.val < k' := by
            have : r.val ≠ j1.val := fun hv => hr1 (Fin.ext hv); omega
          have := hge2 j2 r hr2.symm hp2 hpr k' (Nat.le_of_succ_le hk) h2lt hrlt
          omega
        · by_cases hk2 : j2.val = k'
          · have heq : (⟨k', hk⟩ : Fin m) = j2 := Fin.ext hk2.symm
            rw [heq]; simp [hp2]
            have hrlt : r.val < k' := by
              have : r.val ≠ j2.val := fun hv => hr2 (Fin.ext hv); omega
            have := hge2 j1 r hr1.symm hp1 hpr k' (Nat.le_of_succ_le hk) (by omega) hrlt
            omega
          · by_cases hkr : r.val = k'
            · have heq : (⟨k', hk⟩ : Fin m) = r := Fin.ext hkr.symm
              rw [heq]; simp [hpr]
              have := hge2 j1 j2 h12 hp1 hp2 k' (Nat.le_of_succ_le hk) (by omega) (by omega)
              omega
            · have := ih (Nat.le_of_succ_le hk) (by omega) (by omega) (by omega)
              by_cases hp : 0 < w ⟨k', hk⟩ <;> simp [hp] <;> omega
    have := hge3 m (Nat.le_refl m) j1.isLt j2.isLt r.isLt
    unfold countPos at hc2
    omega
  · have hnn := hw_nn r; grind

/-- Total relaxed count across `n` independent records (`i : Fin n`), each mixing
    over `m` candidate references (`j : Fin m`). -/
def prodTotal {n m : Nat} (W X : Fin n → Fin m → F) : F :=
  OF.finSum (fun i : Fin n => OF.finSum (fun j : Fin m => W i j * X i j))

/-- Total excess fractional support `∑_i (countPos (W i) - 1)` on the product of
    simplices `∏_{i=1}^n Δ_i`. Equals `0` iff every record is hard, and `≤ 1` iff
    at most one record mixes two references while all other `n - 1` records are hard. -/
noncomputable def prodExcess {n m : Nat} (W : Fin n → Fin m → F) : Nat :=
  natFinSum (fun i : Fin n => countPos (W i) - 1)

private theorem prod_one_step_drop
    {n m : Nat} (β2 p q : F) (g a b W : Fin n → Fin m → F)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW_sum : ∀ i, OF.finSum (W i) = 1)
    (hge2 : 2 ≤ prodExcess W) :
    ∃ W' : Fin n → Fin m → F,
      (∀ i j, 0 ≤ W' i j) ∧ (∀ i, OF.finSum (W' i) = 1) ∧
      prodExcess W' < prodExcess W ∧
      hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) ≤
      hNum β2 p q (prodTotal W g) (prodTotal W a) (prodTotal W b) := by
  let totG := prodTotal W g
  let totA := prodTotal W a
  let totB := prodTotal W b
  let cQ := q + β2 * totG
  let cP := p + β2 * totG
  rcases (natFinSum_go_ge2_cases (fun i => countPos (W i) - 1) n (Nat.le_refl n)).1 hge2 with
    ⟨i0, _, hi0_ge2⟩ | ⟨i1, i2, _, _, hi12, hi1_ge1, hi2_ge1⟩
  · -- Case 1: single record i0 has ≥ 3 positive weights!
    have hge3 : 3 ≤ countPos (W i0) := by omega
    obtain ⟨j1, j2, j3, _, _, _, h12, h13, h23, hp1, hp2, hp3⟩ :=
      (exists_three_pos_of_countPos_ge3 (W i0) m (Nat.le_refl m)).1 hge3
    obtain ⟨u1, u2, u3, hnz, hsum0, hg0⟩ :=
      exists_three_nonzero_kernel (g i0 j1) (g i0 j2) (g i0 j3)
    let slopeU := cQ * (u1 * a i0 j1 + u2 * a i0 j2 + u3 * a i0 j3) -
                  cP * (u1 * b i0 j1 + u2 * b i0 j2 + u3 * b i0 j3)
    have horient : ∃ d1 d2 d3 : F, (d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0) ∧
        d1 + d2 + d3 = 0 ∧ d1 * g i0 j1 + d2 * g i0 j2 + d3 * g i0 j3 = 0 ∧
        cQ * (d1 * a i0 j1 + d2 * a i0 j2 + d3 * a i0 j3) -
        cP * (d1 * b i0 j1 + d2 * b i0 j2 + d3 * b i0 j3) ≤ 0 := by
      by_cases hs : slopeU ≤ 0
      · exact ⟨u1, u2, u3, hnz, hsum0, hg0, hs⟩
      · refine ⟨-u1, -u2, -u3, ?_, by grind, by grind, ?_⟩
        · rcases hnz with h | h | h
          · exact Or.inl (by grind)
          · exact Or.inr (Or.inl (by grind))
          · exact Or.inr (Or.inr (by grind))
        · have hneg : cQ * (-u1 * a i0 j1 + -u2 * a i0 j2 + -u3 * a i0 j3) -
              cP * (-u1 * b i0 j1 + -u2 * b i0 j2 + -u3 * b i0 j3) = -slopeU := by grind
          grind
    obtain ⟨d1, d2, d3, hdnz, hdsum, hdg, hdslope⟩ := horient
    have hstep : ∃ s : F, 0 < s ∧
        0 ≤ W i0 j1 + s * d1 ∧ 0 ≤ W i0 j2 + s * d2 ∧ 0 ≤ W i0 j3 + s * d3 ∧
        (W i0 j1 + s * d1 = 0 ∨ W i0 j2 + s * d2 = 0 ∨ W i0 j3 + s * d3 = 0) := by
      have hex_neg : d1 < 0 ∨ d2 < 0 ∨ d3 < 0 := by
        by_cases h1 : d1 < 0
        · exact Or.inl h1
        · by_cases h2 : d2 < 0
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : d3 < 0
            · exact Or.inr (Or.inr h3)
            · exfalso; rcases hdnz with h | h | h <;> grind
      have hok : ∀ (wr dr : F), 0 < wr → dr < 0 → 0 < -wr / dr ∧ wr + (-wr / dr) * dr = 0 := by
        intro wr dr hwr hdr
        have h1 : 0 < -dr := by grind
        have h2 : 0 < wr / (-dr) := OF.div_pos hwr h1
        have hdr0 : dr ≠ 0 := by grind
        have h3 : -wr / dr = wr / (-dr) := by grind
        have h4 : wr + (-wr / dr) * dr = 0 := by grind
        exact ⟨by rw [h3]; exact h2, h4⟩
      have hnn : ∀ (s wr dr : F), 0 < s → 0 < wr → (dr < 0 → s ≤ -wr / dr) → 0 ≤ wr + s * dr := by
        intro s wr dr hs hwr hle
        by_cases hd : dr < 0
        · have hbound := hle hd
          have h2 : s * (-dr) ≤ (-wr / dr) * (-dr) := OF.mul_le_mul_of_nonneg_right hbound (by grind)
          have hdr0 : dr ≠ 0 := by grind
          have h3 : (-wr / dr) * (-dr) = wr := by grind
          grind
        · have := OF.mul_nonneg (by grind : 0 ≤ s) (by grind : 0 ≤ dr); grind
      by_cases h1 : d1 < 0
      · by_cases h2 : d2 < 0
        · by_cases h3 : d3 < 0
          · grind
          · let s1 := -W i0 j1 / d1; let s2 := -W i0 j2 / d2
            obtain ⟨hs1, hz1⟩ := hok (W i0 j1) d1 hp1 h1
            obtain ⟨hs2, hz2⟩ := hok (W i0 j2) d2 hp2 h2
            by_cases hm : s1 ≤ s2
            · exact ⟨s1, hs1, by grind, hnn s1 (W i0 j2) d2 hs1 hp2 (fun _ => hm),
                     hnn s1 (W i0 j3) d3 hs1 hp3 (fun hc => by grind), Or.inl hz1⟩
            · exact ⟨s2, hs2, hnn s2 (W i0 j1) d1 hs2 hp1 (fun _ => by grind), by grind,
                     hnn s2 (W i0 j3) d3 hs2 hp3 (fun hc => by grind), Or.inr (Or.inl hz2)⟩
        · by_cases h3 : d3 < 0
          · let s1 := -W i0 j1 / d1; let s3 := -W i0 j3 / d3
            obtain ⟨hs1, hz1⟩ := hok (W i0 j1) d1 hp1 h1
            obtain ⟨hs3, hz3⟩ := hok (W i0 j3) d3 hp3 h3
            by_cases hm : s1 ≤ s3
            · exact ⟨s1, hs1, by grind, hnn s1 (W i0 j2) d2 hs1 hp2 (fun hc => by grind),
                     hnn s1 (W i0 j3) d3 hs1 hp3 (fun _ => hm), Or.inl hz1⟩
            · exact ⟨s3, hs3, hnn s3 (W i0 j1) d1 hs3 hp1 (fun _ => by grind),
                     hnn s3 (W i0 j2) d2 hs3 hp2 (fun hc => by grind), by grind, Or.inr (Or.inr hz3)⟩
          · let s1 := -W i0 j1 / d1
            obtain ⟨hs1, hz1⟩ := hok (W i0 j1) d1 hp1 h1
            exact ⟨s1, hs1, by grind, hnn s1 (W i0 j2) d2 hs1 hp2 (fun hc => by grind),
                   hnn s1 (W i0 j3) d3 hs1 hp3 (fun hc => by grind), Or.inl hz1⟩
      · by_cases h2 : d2 < 0
        · by_cases h3 : d3 < 0
          · let s2 := -W i0 j2 / d2; let s3 := -W i0 j3 / d3
            obtain ⟨hs2, hz2⟩ := hok (W i0 j2) d2 hp2 h2
            obtain ⟨hs3, hz3⟩ := hok (W i0 j3) d3 hp3 h3
            by_cases hm : s2 ≤ s3
            · exact ⟨s2, hs2, hnn s2 (W i0 j1) d1 hs2 hp1 (fun hc => by grind), by grind,
                     hnn s2 (W i0 j3) d3 hs2 hp3 (fun _ => hm), Or.inr (Or.inl hz2)⟩
            · exact ⟨s3, hs3, hnn s3 (W i0 j1) d1 hs3 hp1 (fun hc => by grind),
                     hnn s3 (W i0 j2) d2 hs3 hp2 (fun _ => by grind), by grind, Or.inr (Or.inr hz3)⟩
          · let s2 := -W i0 j2 / d2
            obtain ⟨hs2, hz2⟩ := hok (W i0 j2) d2 hp2 h2
            exact ⟨s2, hs2, hnn s2 (W i0 j1) d1 hs2 hp1 (fun hc => by grind), by grind,
                   hnn s2 (W i0 j3) d3 hs2 hp3 (fun hc => by grind), Or.inr (Or.inl hz2)⟩
        · have h3 : d3 < 0 := by rcases hex_neg with h | h | h <;> grind
          let s3 := -W i0 j3 / d3
          obtain ⟨hs3, hz3⟩ := hok (W i0 j3) d3 hp3 h3
          exact ⟨s3, hs3, hnn s3 (W i0 j1) d1 hs3 hp1 (fun hc => by grind),
                 hnn s3 (W i0 j2) d2 hs3 hp2 (fun hc => by grind), by grind, Or.inr (Or.inr hz3)⟩
    obtain ⟨s, hs_pos, hnn1, hnn2, hnn3, hhit⟩ := hstep
    let row' : Fin m → F := fun j =>
      W i0 j + ((if j = j1 then s * d1 else 0) + (if j = j2 then s * d2 else 0) + (if j = j3 then s * d3 else 0))
    let W' : Fin n → Fin m → F := fun i j => if i = i0 then row' j else W i j
    have hrow_j1 : row' j1 = W i0 j1 + s * d1 := by show W i0 j1 + _ = _; simp [h12, h13]; grind
    have hrow_j2 : row' j2 = W i0 j2 + s * d2 := by show W i0 j2 + _ = _; simp [h12.symm, h23]; grind
    have hrow_j3 : row' j3 = W i0 j3 + s * d3 := by show W i0 j3 + _ = _; simp [h13.symm, h23.symm]; grind
    have hrow_other : ∀ j, j ≠ j1 → j ≠ j2 → j ≠ j3 → row' j = W i0 j := by
      intro j h1 h2 h3; show W i0 j + _ = _; simp [h1, h2, h3]; grind
    have hW'_nn : ∀ i j, 0 ≤ W' i j := by
      intro i j
      show 0 ≤ (if i = i0 then row' j else W i j)
      by_cases hi : i = i0
      · simp only [hi, ↓reduceIte]
        by_cases h1 : j = j1
        · subst h1; rw [hrow_j1]; exact hnn1
        · by_cases h2 : j = j2
          · subst h2; rw [hrow_j2]; exact hnn2
          · by_cases h3 : j = j3
            · subst h3; rw [hrow_j3]; exact hnn3
            · rw [hrow_other j h1 h2 h3]; exact hW_nn i0 j
      · simp only [hi, ↓reduceIte]; exact hW_nn i j
    have hrow_lin : ∀ f : Fin m → F,
        OF.finSum (fun j => row' j * f j) =
          OF.finSum (fun j => W i0 j * f j) + s * (d1 * f j1 + d2 * f j2 + d3 * f j3) := by
      intro f
      have hpt : ∀ j : Fin m, row' j * f j =
          W i0 j * f j + ((if j = j1 then s * d1 * f j1 else 0) +
                          (if j = j2 then s * d2 * f j2 else 0) +
                          (if j = j3 then s * d3 * f j3 else 0)) := by
        intro j
        show (W i0 j + _) * f j = _
        by_cases h1 : j = j1
        · subst h1; simp [h12, h13]; grind
        · by_cases h2 : j = j2
          · subst h2; simp [h1, h23]; grind
          · by_cases h3 : j = j3
            · subst h3; simp [h1, h2]; grind
            · simp [h1, h2, h3]; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add, OF.finSum_add,
          finSum_indicator_single, finSum_indicator_single, finSum_indicator_single]; grind
    have hW'_sum : ∀ i, OF.finSum (W' i) = 1 := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have heq : OF.finSum (W' i) = OF.finSum (fun j => row' j * (1 : F)) :=
          OF.finSum_eq_of_eq (fun j => by show (if i = i then row' j else W i j) = _; simp; grind)
        rw [heq, hrow_lin (fun _ => 1)]
        have horig : OF.finSum (fun j => W i j * (1 : F)) = OF.finSum (W i) :=
          OF.finSum_eq_of_eq (fun j => by grind)
        rw [horig, hW_sum i]; grind
      · have heq : OF.finSum (W' i) = OF.finSum (W i) :=
          OF.finSum_eq_of_eq (fun j => by show (if i = i0 then row' j else W i j) = _; simp [hi])
        rw [heq, hW_sum i]
    have htot_lin : ∀ X : Fin n → Fin m → F,
        prodTotal W' X = prodTotal W X + s * (d1 * X i0 j1 + d2 * X i0 j2 + d3 * X i0 j3) := by
      intro X
      unfold prodTotal
      have hpt : ∀ i : Fin n, OF.finSum (fun j => W' i j * X i j) =
          OF.finSum (fun j => W i j * X i j) +
          (if i = i0 then s * (d1 * X i0 j1 + d2 * X i0 j2 + d3 * X i0 j3) else 0) := by
        intro i
        by_cases hi : i = i0
        · subst hi
          have heq : OF.finSum (fun j => W' i j * X i j) = OF.finSum (fun j => row' j * X i j) :=
            OF.finSum_eq_of_eq (fun j => by show (if i = i then row' j else W i j) * _ = _; simp)
          rw [heq, hrow_lin (X i)]; simp
        · have heq : OF.finSum (fun j => W' i j * X i j) = OF.finSum (fun j => W i j * X i j) :=
            OF.finSum_eq_of_eq (fun j => by show (if i = i0 then row' j else W i j) * _ = _; simp [hi])
          rw [heq]; simp [hi]; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, finSum_indicator_single]
    have hdrop_row : countPos (W' i0) < countPos (W i0) := by
      have hW'i0 : W' i0 = row' := funext (fun j => by show (if i0 = i0 then row' j else W i0 j) = _; simp)
      rw [hW'i0]
      have hsub : ∀ j, 0 < row' j → 0 < W i0 j := by
        intro j hj
        by_cases h1 : j = j1
        · subst h1; exact hp1
        · by_cases h2 : j = j2
          · subst h2; exact hp2
          · by_cases h3 : j = j3
            · subst h3; exact hp3
            · rw [hrow_other j h1 h2 h3] at hj; exact hj
      rcases hhit with hz1 | hz2 | hz3
      · exact countPos_lt_of_drop (W i0) row' hsub j1 hp1 (by rw [hrow_j1, hz1]; grind)
      · exact countPos_lt_of_drop (W i0) row' hsub j2 hp2 (by rw [hrow_j2, hz2]; grind)
      · exact countPos_lt_of_drop (W i0) row' hsub j3 hp3 (by rw [hrow_j3, hz3]; grind)
    have hdrop : prodExcess W' < prodExcess W := by
      unfold prodExcess
      apply natFinSum_lt_of_single_drop _ _ _ i0
      · omega
      · intro i
        by_cases hi : i = i0
        · subst hi; omega
        · have heq : W' i = W i := funext (fun j => by show (if i = i0 then row' j else W i j) = _; simp [hi])
          rw [heq]; exact Nat.le_refl _
    have hGeq : prodTotal W' g = totG := by rw [htot_lin g, hdg]; grind
    have hHle : hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) ≤
                hNum β2 p q totG totA totB := by
      rw [hGeq, htot_lin a, htot_lin b]
      unfold hNum
      have hdiff : ((q + β2 * totG) * (totA + s * (d1 * a i0 j1 + d2 * a i0 j2 + d3 * a i0 j3)) -
                    (p + β2 * totG) * (totB + s * (d1 * b i0 j1 + d2 * b i0 j2 + d3 * b i0 j3))) -
                   ((q + β2 * totG) * totA - (p + β2 * totG) * totB) =
                   s * (cQ * (d1 * a i0 j1 + d2 * a i0 j2 + d3 * a i0 j3) -
                        cP * (d1 * b i0 j1 + d2 * b i0 j2 + d3 * b i0 j3)) := by grind
      have hle0 := OF.mul_nonneg (by grind : 0 ≤ s)
        (by grind : 0 ≤ -(cQ * (d1 * a i0 j1 + d2 * a i0 j2 + d3 * a i0 j3) -
                          cP * (d1 * b i0 j1 + d2 * b i0 j2 + d3 * b i0 j3)))
      grind
    exact ⟨W', hW'_nn, hW'_sum, hdrop, hHle⟩
  · -- Case 2: two distinct records i1 ≠ i2 each have ≥ 2 positive weights!
    obtain ⟨j1a0, j1b0, _, _, h1ab0, hp1a0, hp1b0⟩ :=
      (exists_three_pos_of_countPos_ge3 (W i1) m (Nat.le_refl m)).2.1 (by unfold countPos at hi1_ge1; omega)
    obtain ⟨j2a0, j2b0, _, _, h2ab0, hp2a0, hp2b0⟩ :=
      (exists_three_pos_of_countPos_ge3 (W i2) m (Nat.le_refl m)).2.1 (by unfold countPos at hi2_ge1; omega)
    -- Construct nonzero kernel (u1, u2) with u1*(g i1 j1a0 - g i1 j1b0) + u2*(g i2 j2a0 - g i2 j2b0) = 0
    let dg10 := g i1 j1a0 - g i1 j1b0
    let dg20 := g i2 j2a0 - g i2 j2b0
    have hker : ∃ u1 u2 : F, (u1 ≠ 0 ∨ u2 ≠ 0) ∧ u1 * dg10 + u2 * dg20 = 0 := by
      by_cases h0 : dg10 = 0
      · exact ⟨1, 0, Or.inl (by grind), by rw [h0]; grind⟩
      · exact ⟨dg20, -dg10, Or.inr (by grind), by grind⟩
    obtain ⟨u1, u2, hunz, hug⟩ := hker
    let slopeU := cQ * (u1 * (a i1 j1a0 - a i1 j1b0) + u2 * (a i2 j2a0 - a i2 j2b0)) -
                  cP * (u1 * (b i1 j1a0 - b i1 j1b0) + u2 * (b i2 j2a0 - b i2 j2b0))
    have horient : ∃ e1 e2 : F, (e1 ≠ 0 ∨ e2 ≠ 0) ∧ e1 * dg10 + e2 * dg20 = 0 ∧
        cQ * (e1 * (a i1 j1a0 - a i1 j1b0) + e2 * (a i2 j2a0 - a i2 j2b0)) -
        cP * (e1 * (b i1 j1a0 - b i1 j1b0) + e2 * (b i2 j2a0 - b i2 j2b0)) ≤ 0 := by
      by_cases hs : slopeU ≤ 0
      · exact ⟨u1, u2, hunz, hug, hs⟩
      · refine ⟨-u1, -u2, ?_, by grind, ?_⟩
        · rcases hunz with h | h
          · exact Or.inl (by grind)
          · exact Or.inr (by grind)
        · have hneg : cQ * (-u1 * (a i1 j1a0 - a i1 j1b0) + -u2 * (a i2 j2a0 - a i2 j2b0)) -
              cP * (-u1 * (b i1 j1a0 - b i1 j1b0) + -u2 * (b i2 j2a0 - b i2 j2b0)) = -slopeU := by grind
          grind
    obtain ⟨e1, e2, henz, heg, heslope⟩ := horient
    -- Orient each pair (j1a, j1b) and (j2a, j2b) by swapping if e_r > 0 so that d1 ≤ 0, d2 ≤ 0!
    have hnorm1 : ∃ (j1a j1b : Fin m) (d1 : F), j1a ≠ j1b ∧ 0 < W i1 j1a ∧ 0 < W i1 j1b ∧ d1 ≤ 0 ∧
        (e1 ≠ 0 → d1 < 0) ∧ ∀ f : Fin m → F, d1 * (f j1a - f j1b) = e1 * (f j1a0 - f j1b0) := by
      by_cases h : e1 ≤ 0
      · exact ⟨j1a0, j1b0, e1, h1ab0, hp1a0, hp1b0, h, fun hne => by grind, fun _ => rfl⟩
      · exact ⟨j1b0, j1a0, -e1, h1ab0.symm, hp1b0, hp1a0, by grind, fun _ => by grind, fun f => by grind⟩
    have hnorm2 : ∃ (j2a j2b : Fin m) (d2 : F), j2a ≠ j2b ∧ 0 < W i2 j2a ∧ 0 < W i2 j2b ∧ d2 ≤ 0 ∧
        (e2 ≠ 0 → d2 < 0) ∧ ∀ f : Fin m → F, d2 * (f j2a - f j2b) = e2 * (f j2a0 - f j2b0) := by
      by_cases h : e2 ≤ 0
      · exact ⟨j2a0, j2b0, e2, h2ab0, hp2a0, hp2b0, h, fun hne => by grind, fun _ => rfl⟩
      · exact ⟨j2b0, j2a0, -e2, h2ab0.symm, hp2b0, hp2a0, by grind, fun _ => by grind, fun f => by grind⟩
    obtain ⟨j1a, j1b, d1, h1ab, hp1a, hp1b, hd1_le, hd1_lt, hd1_eq⟩ := hnorm1
    obtain ⟨j2a, j2b, d2, h2ab, hp2a, hp2b, hd2_le, hd2_lt, hd2_eq⟩ := hnorm2
    have hdnz : d1 < 0 ∨ d2 < 0 := by
      rcases henz with h | h
      · exact Or.inl (hd1_lt h)
      · exact Or.inr (hd2_lt h)
    have hdg : d1 * (g i1 j1a - g i1 j1b) + d2 * (g i2 j2a - g i2 j2b) = 0 := by
      rw [hd1_eq (g i1), hd2_eq (g i2)]; exact heg
    have hdslope : cQ * (d1 * (a i1 j1a - a i1 j1b) + d2 * (a i2 j2a - a i2 j2b)) -
                   cP * (d1 * (b i1 j1a - b i1 j1b) + d2 * (b i2 j2a - b i2 j2b)) ≤ 0 := by
      rw [hd1_eq (a i1), hd2_eq (a i2), hd1_eq (b i1), hd2_eq (b i2)]; exact heslope
    -- Pick exact step s = min(-W i1 j1a / d1, -W i2 j2a / d2) > 0!
    have hstep : ∃ s : F, 0 < s ∧ 0 ≤ W i1 j1a + s * d1 ∧ 0 ≤ W i2 j2a + s * d2 ∧
        (W i1 j1a + s * d1 = 0 ∨ W i2 j2a + s * d2 = 0) := by
      have hok : ∀ (wr dr : F), 0 < wr → dr < 0 → 0 < -wr / dr ∧ wr + (-wr / dr) * dr = 0 := by
        intro wr dr hwr hdr
        have h1 : 0 < -dr := by grind
        have h2 : 0 < wr / (-dr) := OF.div_pos hwr h1
        have hdr0 : dr ≠ 0 := by grind
        have h3 : -wr / dr = wr / (-dr) := by grind
        have h4 : wr + (-wr / dr) * dr = 0 := by grind
        exact ⟨by rw [h3]; exact h2, h4⟩
      by_cases h1 : d1 < 0
      · by_cases h2 : d2 < 0
        · let s1 := -W i1 j1a / d1; let s2 := -W i2 j2a / d2
          obtain ⟨hs1, hz1⟩ := hok (W i1 j1a) d1 hp1a h1
          obtain ⟨hs2, hz2⟩ := hok (W i2 j2a) d2 hp2a h2
          by_cases hm : s1 ≤ s2
          · have h2nn : 0 ≤ W i2 j2a + s1 * d2 := by
              have hmul := OF.mul_le_mul_of_nonneg_right hm (by grind : 0 ≤ -d2)
              have hd20 : d2 ≠ 0 := by grind
              have heq : s2 * (-d2) = W i2 j2a := by grind
              grind
            exact ⟨s1, hs1, by grind, h2nn, Or.inl hz1⟩
          · have h1nn : 0 ≤ W i1 j1a + s2 * d1 := by
              have hmul := OF.mul_le_mul_of_nonneg_right (by grind : s2 ≤ s1) (by grind : 0 ≤ -d1)
              have hd10 : d1 ≠ 0 := by grind
              have heq : s1 * (-d1) = W i1 j1a := by grind
              grind
            exact ⟨s2, hs2, h1nn, by grind, Or.inr hz2⟩
        · have hd20 : d2 = 0 := by grind
          let s1 := -W i1 j1a / d1
          obtain ⟨hs1, hz1⟩ := hok (W i1 j1a) d1 hp1a h1
          exact ⟨s1, hs1, by grind, by rw [hd20]; grind, Or.inl hz1⟩
      · have hd10 : d1 = 0 := by grind
        have h2 : d2 < 0 := by rcases hdnz with h | h <;> grind
        let s2 := -W i2 j2a / d2
        obtain ⟨hs2, hz2⟩ := hok (W i2 j2a) d2 hp2a h2
        exact ⟨s2, hs2, by rw [hd10]; grind, by grind, Or.inr hz2⟩
    obtain ⟨s, hs_pos, hnn1a, hnn2a, hhit⟩ := hstep
    let row1' : Fin m → F := fun j =>
      W i1 j + (if j = j1a then s * d1 else 0) + (if j = j1b then -(s * d1) else 0)
    let row2' : Fin m → F := fun j =>
      W i2 j + (if j = j2a then s * d2 else 0) + (if j = j2b then -(s * d2) else 0)
    let W' : Fin n → Fin m → F := fun i j =>
      if i = i1 then row1' j else if i = i2 then row2' j else W i j
    have hrow1_a : row1' j1a = W i1 j1a + s * d1 := by show W i1 j1a + _ + _ = _; simp [h1ab]; grind
    have hrow1_b : row1' j1b = W i1 j1b - s * d1 := by show W i1 j1b + _ + _ = _; simp [h1ab.symm]; grind
    have hrow1_o : ∀ j, j ≠ j1a → j ≠ j1b → row1' j = W i1 j := by
      intro j ha hb; show W i1 j + _ + _ = _; simp [ha, hb]; grind
    have hrow2_a : row2' j2a = W i2 j2a + s * d2 := by show W i2 j2a + _ + _ = _; simp [h2ab]; grind
    have hrow2_b : row2' j2b = W i2 j2b - s * d2 := by show W i2 j2b + _ + _ = _; simp [h2ab.symm]; grind
    have hrow2_o : ∀ j, j ≠ j2a → j ≠ j2b → row2' j = W i2 j := by
      intro j ha hb; show W i2 j + _ + _ = _; simp [ha, hb]; grind
    have hW'_nn : ∀ i j, 0 ≤ W' i j := by
      intro i j
      show 0 ≤ (if i = i1 then row1' j else if i = i2 then row2' j else W i j)
      by_cases hi1 : i = i1
      · simp only [hi1, ↓reduceIte]
        by_cases ha : j = j1a
        · subst ha; rw [hrow1_a]; exact hnn1a
        · by_cases hb : j = j1b
          · subst hb; rw [hrow1_b]
            have := OF.mul_nonneg (by grind : 0 ≤ s) (by grind : 0 ≤ -d1); grind
          · rw [hrow1_o j ha hb]; exact hW_nn i1 j
      · by_cases hi2 : i = i2
        · simp only [hi1, ↓reduceIte]
          simp only [hi2, ↓reduceIte]
          by_cases ha : j = j2a
          · subst ha; rw [hrow2_a]; exact hnn2a
          · by_cases hb : j = j2b
            · subst hb; rw [hrow2_b]
              have := OF.mul_nonneg (by grind : 0 ≤ s) (by grind : 0 ≤ -d2); grind
            · rw [hrow2_o j ha hb]; exact hW_nn i2 j
        · simp only [hi1, hi2, ↓reduceIte]; exact hW_nn i j
    have hrow1_lin : ∀ f : Fin m → F,
        OF.finSum (fun j => row1' j * f j) =
          OF.finSum (fun j => W i1 j * f j) + s * (d1 * (f j1a - f j1b)) := by
      intro f
      have hpt : ∀ j : Fin m, row1' j * f j =
          W i1 j * f j + ((if j = j1a then s * d1 * f j1a else 0) +
                          (if j = j1b then -(s * d1 * f j1b) else 0)) := by
        intro j
        show (W i1 j + _ + _) * f j = _
        by_cases ha : j = j1a
        · subst ha; simp [h1ab]; grind
        · by_cases hb : j = j1b
          · subst hb; simp [ha]; grind
          · simp [ha, hb]; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add,
          finSum_indicator_single, finSum_indicator_single]; grind
    have hrow2_lin : ∀ f : Fin m → F,
        OF.finSum (fun j => row2' j * f j) =
          OF.finSum (fun j => W i2 j * f j) + s * (d2 * (f j2a - f j2b)) := by
      intro f
      have hpt : ∀ j : Fin m, row2' j * f j =
          W i2 j * f j + ((if j = j2a then s * d2 * f j2a else 0) +
                          (if j = j2b then -(s * d2 * f j2b) else 0)) := by
        intro j
        show (W i2 j + _ + _) * f j = _
        by_cases ha : j = j2a
        · subst ha; simp [h2ab]; grind
        · by_cases hb : j = j2b
          · subst hb; simp [ha]; grind
          · simp [ha, hb]; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add,
          finSum_indicator_single, finSum_indicator_single]; grind
    have hW'_sum : ∀ i, OF.finSum (W' i) = 1 := by
      intro i
      by_cases hi1 : i = i1
      · subst hi1
        have heq : OF.finSum (W' i) = OF.finSum (fun j => row1' j * (1 : F)) :=
          OF.finSum_eq_of_eq (fun j => by show (if i = i then row1' j else _) = _; simp; grind)
        rw [heq, hrow1_lin (fun _ => 1)]
        have horig : OF.finSum (fun j => W i j * (1 : F)) = OF.finSum (W i) :=
          OF.finSum_eq_of_eq (fun j => by grind)
        rw [horig, hW_sum i]; grind
      · by_cases hi2 : i = i2
        · subst hi2
          have heq : OF.finSum (W' i) = OF.finSum (fun j => row2' j * (1 : F)) :=
            OF.finSum_eq_of_eq (fun j => by show (if i = i1 then row1' j else if i = i then row2' j else W i j) = _; simp [hi1]; grind)
          rw [heq, hrow2_lin (fun _ => 1)]
          have horig : OF.finSum (fun j => W i j * (1 : F)) = OF.finSum (W i) :=
            OF.finSum_eq_of_eq (fun j => by grind)
          rw [horig, hW_sum i]; grind
        · have heq : OF.finSum (W' i) = OF.finSum (W i) :=
            OF.finSum_eq_of_eq (fun j => by show (if i = i1 then row1' j else if i = i2 then row2' j else W i j) = _; simp [hi1, hi2])
          rw [heq, hW_sum i]
    have htot_lin : ∀ X : Fin n → Fin m → F,
        prodTotal W' X = prodTotal W X +
          s * (d1 * (X i1 j1a - X i1 j1b) + d2 * (X i2 j2a - X i2 j2b)) := by
      intro X
      unfold prodTotal
      have hpt : ∀ i : Fin n, OF.finSum (fun j => W' i j * X i j) =
          OF.finSum (fun j => W i j * X i j) +
          ((if i = i1 then s * (d1 * (X i1 j1a - X i1 j1b)) else 0) +
           (if i = i2 then s * (d2 * (X i2 j2a - X i2 j2b)) else 0)) := by
        intro i
        by_cases hi1 : i = i1
        · subst hi1
          have heq : OF.finSum (fun j => W' i j * X i j) = OF.finSum (fun j => row1' j * X i j) :=
            OF.finSum_eq_of_eq (fun j => by show (if i = i then row1' j else _) * _ = _; simp)
          rw [heq, hrow1_lin (X i)]; simp [hi12]; grind
        · by_cases hi2 : i = i2
          · subst hi2
            have heq : OF.finSum (fun j => W' i j * X i j) = OF.finSum (fun j => row2' j * X i j) :=
              OF.finSum_eq_of_eq (fun j => by show (if i = i1 then row1' j else if i = i then row2' j else W i j) * _ = _; simp [hi1])
            rw [heq, hrow2_lin (X i)]; simp [hi1]; grind
          · have heq : OF.finSum (fun j => W' i j * X i j) = OF.finSum (fun j => W i j * X i j) :=
              OF.finSum_eq_of_eq (fun j => by show (if i = i1 then row1' j else if i = i2 then row2' j else W i j) * _ = _; simp [hi1, hi2])
            rw [heq]; simp [hi1, hi2]; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add,
          finSum_indicator_single, finSum_indicator_single]; grind
    -- Support never grows on any row, and strictly drops on i1 or i2!
    have hsub1 : ∀ j, 0 < row1' j → 0 < W i1 j := by
      intro j hj
      by_cases ha : j = j1a
      · subst ha; exact hp1a
      · by_cases hb : j = j1b
        · subst hb; exact hp1b
        · rw [hrow1_o j ha hb] at hj; exact hj
    have hsub2 : ∀ j, 0 < row2' j → 0 < W i2 j := by
      intro j hj
      by_cases ha : j = j2a
      · subst ha; exact hp2a
      · by_cases hb : j = j2b
        · subst hb; exact hp2b
        · rw [hrow2_o j ha hb] at hj; exact hj
    have hW'i1 : W' i1 = row1' := funext (fun j => by show (if i1 = i1 then row1' j else _) = _; simp)
    have hW'i2 : W' i2 = row2' := funext (fun j => by show (if i2 = i1 then row1' j else if i2 = i2 then row2' j else W i2 j) = _; simp [hi12.symm])
    have hle_all : ∀ i, countPos (W' i) - 1 ≤ countPos (W i) - 1 := by
      intro i
      by_cases hi1 : i = i1
      · subst hi1; rw [hW'i1]
        have := countPosGo_le (W i) row1' hsub1 m (Nat.le_refl m)
        unfold countPos; omega
      · by_cases hi2 : i = i2
        · subst hi2; rw [hW'i2]
          have := countPosGo_le (W i) row2' hsub2 m (Nat.le_refl m)
          unfold countPos; omega
        · have heq : W' i = W i := funext (fun j => by show (if i = i1 then row1' j else if i = i2 then row2' j else W i j) = _; simp [hi1, hi2])
          rw [heq]; exact Nat.le_refl _
    have hdrop : prodExcess W' < prodExcess W := by
      unfold prodExcess
      rcases hhit with hz1 | hz2
      · have hlt1 : countPos (W' i1) < countPos (W i1) := by
          rw [hW'i1]; exact countPos_lt_of_drop (W i1) row1' hsub1 j1a hp1a (by rw [hrow1_a, hz1]; grind)
        exact natFinSum_lt_of_single_drop _ _ hle_all i1 (by omega)
      · have hlt2 : countPos (W' i2) < countPos (W i2) := by
          rw [hW'i2]; exact countPos_lt_of_drop (W i2) row2' hsub2 j2a hp2a (by rw [hrow2_a, hz2]; grind)
        exact natFinSum_lt_of_single_drop _ _ hle_all i2 (by omega)
    have hGeq : prodTotal W' g = totG := by rw [htot_lin g, hdg]; grind
    have hHle : hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) ≤
                hNum β2 p q totG totA totB := by
      rw [hGeq, htot_lin a, htot_lin b]
      unfold hNum
      have hdiff : ((q + β2 * totG) * (totA + s * (d1 * (a i1 j1a - a i1 j1b) + d2 * (a i2 j2a - a i2 j2b))) -
                    (p + β2 * totG) * (totB + s * (d1 * (b i1 j1a - b i1 j1b) + d2 * (b i2 j2a - b i2 j2b)))) -
                   ((q + β2 * totG) * totA - (p + β2 * totG) * totB) =
                   s * (cQ * (d1 * (a i1 j1a - a i1 j1b) + d2 * (a i2 j2a - a i2 j2b)) -
                        cP * (d1 * (b i1 j1a - b i1 j1b) + d2 * (b i2 j2a - b i2 j2b))) := by grind
      have hle0 := OF.mul_nonneg (by grind : 0 ≤ s)
        (by grind : 0 ≤ -(cQ * (d1 * (a i1 j1a - a i1 j1b) + d2 * (a i2 j2a - a i2 j2b)) -
                          cP * (d1 * (b i1 j1a - b i1 j1b) + d2 * (b i2 j2a - b i2 j2b))))
      grind
    exact ⟨W', hW'_nn, hW'_sum, hdrop, hHle⟩

private theorem prod_reduce_to_excess_le1
    {n m : Nat} (β2 p q : F) (g a b : Fin n → Fin m → F) :
    ∀ (k : Nat) (W : Fin n → Fin m → F),
      prodExcess W ≤ k → (∀ i j, 0 ≤ W i j) → (∀ i, OF.finSum (W i) = 1) →
      ∃ W' : Fin n → Fin m → F,
        (∀ i j, 0 ≤ W' i j) ∧ (∀ i, OF.finSum (W' i) = 1) ∧ prodExcess W' ≤ 1 ∧
        hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) ≤
        hNum β2 p q (prodTotal W g) (prodTotal W a) (prodTotal W b) := by
  intro k
  induction k with
  | zero => intro W hle hnn hsum; exact ⟨W, hnn, hsum, by omega, by grind⟩
  | succ k' ih =>
    intro W hle hnn hsum
    by_cases h1 : prodExcess W ≤ 1
    · exact ⟨W, hnn, hsum, h1, by grind⟩
    · obtain ⟨W1, h1nn, h1sum, hdrop, hH1⟩ := prod_one_step_drop β2 p q g a b W hnn hsum (by omega)
      obtain ⟨W2, h2nn, h2sum, he1, hH2⟩ := ih W1 (by omega) h1nn h1sum
      exact ⟨W2, h2nn, h2sum, he1, by grind⟩

/-- **Theorem 10F (Full Multi-Record Product-of-Simplices Reduction & End-to-End `K_max / 4` Gap)**:
    Closes the entire `n`-record theory of `panel-fragility-20261129/THEORY.md` §3:
    For ANY `n` independent records each with `m` candidate references `(g i j, a i j, b i j)`,
    ANY relaxed strategy `W ∈ ∏_{i=1}^n Δ_i` (`W i j ≥ 0`, `∑_j W i j = 1`), and any
    single-record curvature upper bound `Kmax ≥ 0` (`∀ i j1 j2, β2*(g i j2 - g i j1)*((a i j2 - b i j2) - (a i j1 - b i j1)) ≤ Kmax`):
    1. **Product-of-Simplices Face Reduction**: There exists a relaxed strategy `W' ∈ ∏_i Δ_i`
       with `prodExcess W' ≤ 1` (i.e., **at most one** record mixes two references while all
       other `n - 1` records are strictly hard!) satisfying `H_β(W') ≤ H_β(W)`.
    2. **End-to-End Hard-vs-Relaxed `Kmax / 4` Rounding Guarantee**: There exists a pure
       hard assignment `hard : Fin n → Fin m` (each record selects exactly one reference)
       whose oriented numerator satisfies:
       `H_β(hard) - H_β(W) ≤ Kmax / 4`! -/
theorem thm10f_multirecord_product_simplex_reduction_and_gap
    {n m : Nat} (β2 p q Kmax : F) (hKmax : 0 ≤ Kmax)
    (g a b W : Fin n → Fin m → F)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW_sum : ∀ i, OF.finSum (W i) = 1)
    (hKbound : ∀ (i : Fin n) (j1 j2 : Fin m),
      β2 * (g i j2 - g i j1) * ((a i j2 - b i j2) - (a i j1 - b i j1)) ≤ Kmax) :
    -- (1) Reduction to at most one 2-way mixed record
    (∃ W' : Fin n → Fin m → F,
      (∀ i j, 0 ≤ W' i j) ∧ (∀ i, OF.finSum (W' i) = 1) ∧ prodExcess W' ≤ 1 ∧
      hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) ≤
      hNum β2 p q (prodTotal W g) (prodTotal W a) (prodTotal W b))
    -- (2) End-to-end pure hard configuration within Kmax / 4 of arbitrary relaxed W
    ∧ (∃ hard : Fin n → Fin m,
        hNum β2 p q (OF.finSum (fun i => g i (hard i)))
                    (OF.finSum (fun i => a i (hard i)))
                    (OF.finSum (fun i => b i (hard i))) -
        hNum β2 p q (prodTotal W g) (prodTotal W a) (prodTotal W b) ≤ Kmax / 4) := by
  obtain ⟨W', hW'_nn, hW'_sum, hex1, hHle⟩ :=
    prod_reduce_to_excess_le1 β2 p q g a b (prodExcess W) W (Nat.le_refl _) hW_nn hW_sum
  refine ⟨⟨W', hW'_nn, hW'_sum, hex1, hHle⟩, ?_⟩
  have hge1_all : ∀ i : Fin n, 1 ≤ countPos (W' i) :=
    fun i => countPos_pos_of_sum_one (W' i) (hW'_nn i) (hW'_sum i)
  -- Helper: extract hard index for any row with countPos = 1
  have hHardRow : ∀ i : Fin n, countPos (W' i) = 1 →
      ∃ j0 : Fin m, ∀ X : Fin n → Fin m → F, OF.finSum (fun j => W' i j * X i j) = X i j0 := by
    intro i hc1
    obtain ⟨j0, _, hsupp⟩ := support_of_countPos_eq1 (W' i) (hW'_nn i) hc1
    have hw1 : W' i j0 = 1 := by
      have h := finSum_support_one (W' i) (fun _ => (1 : F)) j0 hsupp
      have hl : OF.finSum (fun j => W' i j * (1 : F)) = OF.finSum (W' i) :=
        OF.finSum_eq_of_eq (fun j => by grind)
      rw [hl, hW'_sum i] at h; grind
    refine ⟨j0, fun X => ?_⟩
    rw [finSum_support_one (W' i) (X i) j0 hsupp, hw1]; grind
  by_cases hex0 : prodExcess W' = 0
  · -- All n records are already hard! Gap is ≤ 0 ≤ Kmax / 4!
    have hall1 : ∀ i : Fin n, countPos (W' i) = 1 := by
      intro i
      have hz := (natFinSum_go_le1_structure (fun r => countPos (W' r) - 1) n (Nat.le_refl n)).1 hex0 i i.isLt
      have hge := hge1_all i
      omega
    have hex_hard : ∀ i : Fin n, ∃ j0 : Fin m,
        ∀ X : Fin n → Fin m → F, OF.finSum (fun j => W' i j * X i j) = X i j0 :=
      fun i => hHardRow i (hall1 i)
    let hard : Fin n → Fin m := fun i => Classical.choose (hex_hard i)
    have hhard_eq : ∀ (X : Fin n → Fin m → F), prodTotal W' X = OF.finSum (fun i => X i (hard i)) := by
      intro X
      unfold prodTotal
      exact OF.finSum_eq_of_eq (fun i => Classical.choose_spec (hex_hard i) X)
    refine ⟨hard, ?_⟩
    rw [← hhard_eq g, ← hhard_eq a, ← hhard_eq b]
    grind
  · -- Exactly one record iStar has countPos = 2; all other records have countPos = 1!
    have hex_eq1 : prodExcess W' = 1 := by omega
    obtain ⟨iStar, _, hfStar, hother⟩ :=
      (natFinSum_go_le1_structure (fun r => countPos (W' r) - 1) n (Nat.le_refl n)).2 hex_eq1
    have hcStar : countPos (W' iStar) = 2 := by have := hge1_all iStar; omega
    obtain ⟨j1, j2, h12, hp1, hp2, hsuppStar⟩ := support_of_countPos_eq2 (W' iStar) (hW'_nn iStar) hcStar
    have hwsum2 : W' iStar j1 + W' iStar j2 = 1 := by
      have h := finSum_support_two (W' iStar) (fun _ => (1 : F)) j1 j2 h12 hsuppStar
      have hl : OF.finSum (fun j => W' iStar j * (1 : F)) = OF.finSum (W' iStar) :=
        OF.finSum_eq_of_eq (fun j => by grind)
      rw [hl, hW'_sum iStar] at h; grind
    let t : F := W' iStar j2
    have ht0 : 0 ≤ t := by grind
    have ht1 : t ≤ 1 := by grind
    -- For every i ≠ iStar, pick its unique hard reference
    have hex_other : ∀ i : Fin n, i ≠ iStar → ∃ j0 : Fin m,
        ∀ X : Fin n → Fin m → F, OF.finSum (fun j => W' i j * X i j) = X i j0 := by
      intro i hne
      have hz := hother i i.isLt hne
      have hge := hge1_all i
      exact hHardRow i (by omega)
    -- Build the two hard configurations hard1 (choosing j1 at iStar) and hard2 (choosing j2 at iStar)
    let hard1 : Fin n → Fin m := fun i =>
      if h : i = iStar then j1 else Classical.choose (hex_other i h)
    let hard2 : Fin n → Fin m := fun i =>
      if h : i = iStar then j2 else Classical.choose (hex_other i h)
    -- Express prodTotal W' X as convex combination (1 - t) * X_hard1 + t * X_hard2!
    have hconv : ∀ X : Fin n → Fin m → F,
        prodTotal W' X =
          (1 - t) * OF.finSum (fun i => X i (hard1 i)) + t * OF.finSum (fun i => X i (hard2 i)) := by
      intro X
      unfold prodTotal
      rw [← OF.finSum_mul_left (1 - t), ← OF.finSum_mul_left t, ← OF.finSum_add]
      apply OF.finSum_eq_of_eq
      intro i
      by_cases hi : i = iStar
      · subst hi
        have h1 : hard1 i = j1 := by simp [hard1]
        have h2 : hard2 i = j2 := by simp [hard2]
        rw [h1, h2, finSum_support_two (W' i) (X i) j1 j2 h12 hsuppStar]
        have hw1 : W' i j1 = 1 - t := by grind
        rw [hw1]
      · have h1 : hard1 i = Classical.choose (hex_other i hi) := by simp [hard1, hi]
        have h2 : hard2 i = Classical.choose (hex_other i hi) := by simp [hard2, hi]
        rw [h1, h2, Classical.choose_spec (hex_other i hi) X]
        grind
    -- Compute difference between hard2 and hard1 totals: only iStar differs!
    have hdiff_tot : ∀ X : Fin n → Fin m → F,
        OF.finSum (fun i => X i (hard2 i)) - OF.finSum (fun i => X i (hard1 i)) =
          X iStar j2 - X iStar j1 := by
      intro X
      rw [← OF.finSum_sub]
      have hpt : ∀ i : Fin n, X i (hard2 i) - X i (hard1 i) =
          if i = iStar then X iStar j2 - X iStar j1 else 0 := by
        intro i
        by_cases hi : i = iStar
        · subst hi; simp [hard1, hard2]
        · simp [hard1, hard2, hi]; grind
      rw [OF.finSum_eq_of_eq hpt, finSum_indicator_single]
    let g1 := OF.finSum (fun i => g i (hard1 i))
    let a1 := OF.finSum (fun i => a i (hard1 i))
    let b1 := OF.finSum (fun i => b i (hard1 i))
    let g2 := OF.finSum (fun i => g i (hard2 i))
    let a2 := OF.finSum (fun i => a i (hard2 i))
    let b2 := OF.finSum (fun i => b i (hard2 i))
    let H1 := hNum β2 p q g1 a1 b1
    let H2 := hNum β2 p q g2 a2 b2
    let Kpair := β2 * (g2 - g1) * ((a2 - b2) - (a1 - b1))
    have hK_le : Kpair ≤ Kmax := by
      have hdg_eq : g2 - g1 = g iStar j2 - g iStar j1 := hdiff_tot g
      have hda_eq : a2 - a1 = a iStar j2 - a iStar j1 := hdiff_tot a
      have hdb_eq : b2 - b1 = b iStar j2 - b iStar j1 := hdiff_tot b
      have hKeq : Kpair = β2 * (g iStar j2 - g iStar j1) *
          ((a iStar j2 - b iStar j2) - (a iStar j1 - b iStar j1)) := by
        show β2 * (g2 - g1) * ((a2 - b2) - (a1 - b1)) = _
        rw [hdg_eq]
        have hD : (a2 - b2) - (a1 - b1) = (a2 - a1) - (b2 - b1) := by grind
        rw [hD, hda_eq, hdb_eq]; grind
      rw [hKeq]; exact hKbound iStar j1 j2
    have hQuad : hNum β2 p q (prodTotal W' g) (prodTotal W' a) (prodTotal W' b) =
        (1 - t) * H1 + t * H2 - t * (1 - t) * Kpair := by
      rw [hconv g, hconv a, hconv b]
      exact (thm10b_two_protocol_reversal_iff β2 p q g1 a1 b1 g2 a2 b2 1 1 0 (by grind) (by grind)).1 t
    -- Apply Theorem 10D(2) rounding bound to (H1, H2, Kpair, Kmax, t)!
    have hRound := (thm10d_per_record_quarter_gap_and_dinkelbach
      H1 H2 Kpair Kmax t 1 0 1 0 1 0 0 ht0 ht1 hK_le hKmax).2.1
    rw [← hQuad] at hRound
    rcases hRound with h1win | h2win
    · exact ⟨hard1, by grind⟩
    · exact ⟨hard2, by grind⟩

end Paper10
end FormalProofs
