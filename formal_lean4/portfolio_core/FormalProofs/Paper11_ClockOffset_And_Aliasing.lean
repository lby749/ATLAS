/-
  FormalProofs/Paper11_ClockOffset_And_Aliasing.lean
  Zero-axiom, zero-sorry Lean 4 formal proofs for Paper 11
  (Cross-Domain Discrete Clock & Multi-Band Aliasing Theory):
  - Part A: Daily Precipitation Clock Offset & Directed Event Synchronization
    (research/autonomous_20261129/研究报告.md, §数学推导与竞争解释)
  - Part B: Multi-Band Daily Aliasing & Subspace Separation
    (research/astro_alias_20261129/REPORT.md, §可以证明的范围)

  Key formal theorems proved with zero custom axioms:
  1. `thm11a_hermite_floor_sum_identity`:
     General discrete Hermite/floor identity for ANY integer period `P > 0`
     and ANY integer `x : Int`:
     `∑_{q=0}^{P-1} floor((x - q) / P) = x - (P - 1)`, specialized to `P = 24`:
     `∑_{q=0}^{23} floor((x - q) / 24) = x - 23`.
  2. `thm11b_daily_clock_lag_and_feasible_interval`:
     (1) Exact 24-phase counterfactual mean day-lag identity `∑_{q=0}^{23} D(q) = d - δ`;
     (2) Synchronous-clock (`φA = φB`) no-reversal monotonicity `tA ≤ tB → LA ≤ LB`;
     (3) Exact tight feasible hourly-lag interval `24*D + δ - 23 ≤ tB - tA ≤ 24*D + δ + 23`
         and sign-certification criteria;
     (4) Concrete reversal counterexample (`d = 3, δ = 7`): B occurs 3 hours AFTER A,
         yet 4 of 24 uniform phases strictly label `LB < LA` (`∑ D = -4`).
  3. `thm11c_multiband_daily_alias_subspace_equivalence`:
     Over any `[OrderedField F]`, per-band 2D orthogonal rotations (`c_b² + s_b² = 1`)
     induced by daily-locked sampling `t = n + τ_b` under integer frequency shift
     `g = f + m` preserve each band's 3D affine-harmonic column space bijectively,
     yielding IDENTICAL weighted least-squares residual sets across arbitrary bands,
     nonnegative weights, and observations.
  4. `thm11d_subspace_separation_noise_margin`:
     Over any `[OrderedField F]` in arbitrary dimension `N`, decomposing noise
     `e = e_in + e_out` relative to `V_f + V_g`, the orthogonal complement `e_out`
     cancels identically from the residual energy difference, and whenever
     `‖(I - P_g) s‖² ≥ δ ‖s‖²` and `4 ‖e_in‖² < δ ‖s‖²` (`‖e_in‖ < √δ ‖s‖ / 2`),
     the true-frequency residual is STRICTLY smaller than the alias residual:
     `‖(I - P_f)(s + e)‖² < ‖(I - P_g)(s + e)‖²`.
-/

import FormalProofs.Common

namespace FormalProofs
namespace Paper11

/-! ### Part A: Daily Precipitation Clock Offset & Directed Event Synchronization -/

/-- Sum of an `Int`-valued function over `q = 0, 1, ..., n - 1`. -/
def intSumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSumRange f n + f n

/-- Mathematical floor division `floor(x / P)` for `P > 0` via Euclidean division
    `Int.ediv` (which coincides identically with mathematical floor division whenever `P > 0`,
    satisfying `P * floorDiv x P ≤ x < P * (floorDiv x P + 1)`). -/
def floorDiv (x : Int) (P : Nat) : Int := x / (P : Int)

private theorem floorDiv_spec (x : Int) {P : Nat} (hP : 0 < P) :
    (P : Int) * floorDiv x P ≤ x ∧ x < (P : Int) * (floorDiv x P + 1) := by
  unfold floorDiv
  have hP' : (0 : Int) < (P : Int) := by omega
  have hdm : (P : Int) * (x / (P : Int)) + x % (P : Int) = x := by
    have := Int.emod_add_mul_ediv x (P : Int)
    omega
  have hmod_nn : 0 ≤ x % (P : Int) := Int.emod_nonneg x (by omega : (P : Int) ≠ 0)
  have hmod_lt : x % (P : Int) < (P : Int) := Int.emod_lt_of_pos x hP'
  have hexp : (P : Int) * (x / (P : Int) + 1) = (P : Int) * (x / (P : Int)) + (P : Int) := by grind
  omega

private theorem floorDiv_unique {x q : Int} {P : Nat} (hP : 0 < P)
    (hlo : (P : Int) * q ≤ x) (hhi : x < (P : Int) * (q + 1)) :
    floorDiv x P = q := by
  have ⟨h1, h2⟩ := floorDiv_spec x hP
  have hlt1 : (P : Int) * floorDiv x P < (P : Int) * (q + 1) := by omega
  have hlt2 : (P : Int) * q < (P : Int) * (floorDiv x P + 1) := by omega
  have hle1 : floorDiv x P < q + 1 := by
    apply Classical.byContradiction
    intro hc
    have hge : q + 1 ≤ floorDiv x P := by omega
    have hmul : (P : Int) * (q + 1) ≤ (P : Int) * floorDiv x P :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega
  have hle2 : q < floorDiv x P + 1 := by
    apply Classical.byContradiction
    intro hc
    have hge : floorDiv x P + 1 ≤ q := by omega
    have hmul : (P : Int) * (floorDiv x P + 1) ≤ (P : Int) * q :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega
  omega

private theorem intSumRange_const (c : Int) (n : Nat) :
    intSumRange (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [intSumRange]
  | succ m ih =>
    unfold intSumRange
    rw [ih]
    have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [this]; grind

private theorem intSumRange_congr {f g : Nat → Int} (n : Nat)
    (h : ∀ i, i < n → f i = g i) : intSumRange f n = intSumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold intSumRange
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem intSumRange_sub (f g : Nat → Int) (n : Nat) :
    intSumRange (fun i => f i - g i) n = intSumRange f n - intSumRange g n := by
  induction n with
  | zero => simp [intSumRange]
  | succ m ih => unfold intSumRange; rw [ih]; omega

/-- **Theorem 11A (Discrete Hermite / Floor-Sum Identity, General `P > 0` & `P = 24`)**:
    For ANY integer period `P > 0` and ANY `x : Int`:
    `∑_{q=0}^{P-1} floor((x - q) / P) = x - (P - 1)`.
    In particular, for 24-hour daily accumulation clocks (`P = 24`):
    `∑_{q=0}^{23} floor((x - q) / 24) = x - 23`. -/
theorem thm11a_hermite_floor_sum_identity (x : Int) {P : Nat} (hP : 0 < P) :
    intSumRange (fun q => floorDiv (x - (q : Int)) P) P = x - ((P : Int) - 1) := by
  let k := floorDiv x P
  let r := x - (P : Int) * k
  have ⟨hlo, hhi⟩ := floorDiv_spec x hP
  have hk_add : (P : Int) * (k + 1) = (P : Int) * k + (P : Int) := by grind
  have hk_sub : (P : Int) * (k - 1) = (P : Int) * k - (P : Int) := by grind
  have hk_sub1 : (P : Int) * (k - 1 + 1) = (P : Int) * k := by grind
  have hr_nn : 0 ≤ r := by
    show 0 ≤ x - (P : Int) * floorDiv x P; omega
  have hr_lt : r < (P : Int) := by
    show x - (P : Int) * floorDiv x P < (P : Int)
    have : (P : Int) * (floorDiv x P + 1) = (P : Int) * floorDiv x P + (P : Int) := by grind
    omega
  have hrNat_eq : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nn
  let rn : Nat := r.toNat
  have hrn_lt : rn < P := by omega
  -- Evaluate floorDiv (x - q) P piecewise for q ≤ rn vs q > rn
  have hpiece : ∀ q : Nat, q < P →
      floorDiv (x - (q : Int)) P = if q ≤ rn then k else k - 1 := by
    intro q hq
    by_cases hle : q ≤ rn
    · simp only [hle, ↓reduceIte]
      apply floorDiv_unique hP
      · show (P : Int) * k ≤ x - (q : Int); omega
      · rw [hk_add]; omega
    · simp only [hle, ↓reduceIte]
      apply floorDiv_unique hP
      · rw [hk_sub]; omega
      · rw [hk_sub1]; omega
  -- Compute prefix sum for n ≤ P using exact piecewise formula
  have hprefix : ∀ n : Nat, n ≤ P →
      intSumRange (fun q => floorDiv (x - (q : Int)) P) n =
        if n ≤ rn + 1 then (n : Int) * k
        else ((rn + 1 : Nat) : Int) * k + ((n - (rn + 1) : Nat) : Int) * (k - 1) := by
    intro n
    induction n with
    | zero => intro _; simp [intSumRange]
    | succ m ih =>
      intro hm
      unfold intSumRange
      rw [ih (by omega), hpiece m (by omega)]
      by_cases h1 : m ≤ rn
      · have h2 : m + 1 ≤ rn + 1 := by omega
        have h3 : m ≤ rn + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [this]; grind
      · have h2 : ¬ (m + 1 ≤ rn + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        by_cases h3 : m ≤ rn + 1
        · have heq : m = rn + 1 := by omega
          subst heq
          simp only [h3, ↓reduceIte]
          have hsub : ((rn + 1 + 1 - (rn + 1) : Nat) : Int) = 1 := by omega
          rw [hsub]; grind
        · simp only [h3, ↓reduceIte]
          have hsub : ((m + 1 - (rn + 1) : Nat) : Int) = ((m - (rn + 1) : Nat) : Int) + 1 := by omega
          rw [hsub]; grind
  have hfull := hprefix P (Nat.le_refl P)
  by_cases hlast : P ≤ rn + 1
  · have hrn_eq : rn + 1 = P := by omega
    simp only [hlast, ↓reduceIte] at hfull
    rw [hfull]; omega
  · simp only [hlast, ↓reduceIte] at hfull
    rw [hfull]
    have hcast1 : ((rn + 1 : Nat) : Int) = r + 1 := by omega
    have hcast2 : ((P - (rn + 1) : Nat) : Int) = (P : Int) - (r + 1) := by omega
    rw [hcast1, hcast2]
    have hmul : (r + 1) * k + ((P : Int) - (r + 1)) * (k - 1) =
        (P : Int) * k + r - ((P : Int) - 1) := by grind
    omega

/-- Specialization to 24-hour daily accumulation clocks. -/
theorem thm11a_floor24_sum_identity (x : Int) :
    intSumRange (fun q => floorDiv (x - (q : Int)) 24) 24 = x - 23 := by
  have h := thm11a_hermite_floor_sum_identity x (P := 24) (by omega)
  omega

/-- **Theorem 11B (Daily Precipitation Clock Offset: Mean Identity, No-Reversal, Interval, & Counterexample)**:
    For two fixed hourly event timestamps `tA, tB : Int` and station daily-accumulation
    cutoffs `φA, φB : Int`, let `LA(q) = floor((tA - (φA + q)) / 24)`,
    `LB(q) = floor((tB - (φB + q)) / 24)`, `D(q) = LB(q) - LA(q)`,
    `d = tB - tA`, and `δ = φB - φA`. Then:
    1. **24-Phase Mean Day-Lag Identity**: `∑_{q=0}^{23} D(q) = d - δ`.
    2. **Synchronous-Clock Monotonicity (No Reversal)**: When `φA = φB`,
       `tA ≤ tB → LA(0) ≤ LB(0)` (same-day compression is possible, sign reversal is impossible).
    3. **Exact Feasible Hourly-Lag Interval**: For `D0 = LB(0) - LA(0)`,
       `24 * D0 + δ - 23 ≤ tB - tA ∧ tB - tA ≤ 24 * D0 + δ + 23`; hence
       `0 < 24 * D0 + δ - 23 → tA < tB` and `24 * D0 + δ + 23 < 0 → tB < tA`.
    4. **Concrete Clock-Offset Reversal Counterexample (`d = 3, δ = 7`)**:
       With `tA = 0, tB = 3, φA = 0, φB = 7` (`tB > tA`), the 24-phase sum equals `-4`,
       and strictly 4 phases (`q ∈ {0, 1, 2, 3}`) satisfy `LB(q) < LA(q)`! -/
theorem thm11b_daily_clock_lag_and_feasible_interval
    (tA tB φA φB : Int) :
    let LA := fun q : Nat => floorDiv (tA - (φA + (q : Int))) 24
    let LB := fun q : Nat => floorDiv (tB - (φB + (q : Int))) 24
    let D := fun q : Nat => LB q - LA q
    let d := tB - tA
    let δ := φB - φA
    -- (1) Exact 24-phase mean identity
    intSumRange D 24 = d - δ
    -- (2) Synchronous clock no-reversal monotonicity
    ∧ (φA = φB → tA ≤ tB → LA 0 ≤ LB 0)
    -- (3) Exact feasible hourly-lag interval & direction certification
    ∧ (24 * D 0 + δ - 23 ≤ d ∧ d ≤ 24 * D 0 + δ + 23)
    ∧ (0 < 24 * D 0 + δ - 23 → tA < tB)
    ∧ (24 * D 0 + δ + 23 < 0 → tB < tA)
    -- (4) Concrete counterexample: d = 3 (B later than A), δ = 7 -> 4 phases reverse sign!
    ∧ (let cD := fun q : Nat => floorDiv (3 - (7 + (q : Int))) 24 - floorDiv (0 - (0 + (q : Int))) 24
       intSumRange cD 24 = -4 ∧
       intSumRange (fun q => if cD q < 0 then 1 else 0) 24 = 4) := by
  intro LA LB D d δ
  -- (1) 24-phase mean identity
  have hMean : intSumRange D 24 = d - δ := by
    have hsub := intSumRange_sub LB LA 24
    have hA : intSumRange LA 24 = (tA - φA) - 23 := by
      have hc : intSumRange LA 24 = intSumRange (fun q => floorDiv ((tA - φA) - (q : Int)) 24) 24 := by
        apply intSumRange_congr; intro q _; show floorDiv (tA - (φA + (q : Int))) 24 = _; congr 1; omega
      rw [hc, thm11a_floor24_sum_identity]
    have hB : intSumRange LB 24 = (tB - φB) - 23 := by
      have hc : intSumRange LB 24 = intSumRange (fun q => floorDiv ((tB - φB) - (q : Int)) 24) 24 := by
        apply intSumRange_congr; intro q _; show floorDiv (tB - (φB + (q : Int))) 24 = _; congr 1; omega
      rw [hc, thm11a_floor24_sum_identity]
    show intSumRange (fun q => LB q - LA q) 24 = (tB - tA) - (φB - φA)
    rw [hsub, hA, hB]; omega
  -- (2) Synchronous clock no-reversal
  have hSync : φA = φB → tA ≤ tB → LA 0 ≤ LB 0 := by
    intro hφ hle
    have ⟨hA1, hA2⟩ := floorDiv_spec (tA - (φA + ((0 : Nat) : Int))) (P := 24) (by omega)
    have ⟨hB1, hB2⟩ := floorDiv_spec (tB - (φB + ((0 : Nat) : Int))) (P := 24) (by omega)
    show floorDiv (tA - (φA + ((0 : Nat) : Int))) 24 ≤ floorDiv (tB - (φB + ((0 : Nat) : Int))) 24
    omega
  -- (3) Feasible hourly-lag interval
  have hInt : 24 * D 0 + δ - 23 ≤ d ∧ d ≤ 24 * D 0 + δ + 23 := by
    have ⟨hA1, hA2⟩ := floorDiv_spec (tA - (φA + (0 : Nat))) (P := 24) (by omega)
    have ⟨hB1, hB2⟩ := floorDiv_spec (tB - (φB + (0 : Nat))) (P := 24) (by omega)
    show 24 * (floorDiv (tB - (φB + (0 : Nat))) 24 - floorDiv (tA - (φA + (0 : Nat))) 24) + (φB - φA) - 23 ≤ tB - tA ∧
         tB - tA ≤ 24 * (floorDiv (tB - (φB + (0 : Nat))) 24 - floorDiv (tA - (φA + (0 : Nat))) 24) + (φB - φA) + 23
    omega
  -- (4) Concrete counterexample (d = 3, δ = 7)
  have hEx :
      let cD := fun q : Nat => floorDiv (3 - (7 + (q : Int))) 24 - floorDiv (0 - (0 + (q : Int))) 24
      intSumRange cD 24 = -4 ∧
      intSumRange (fun q => if cD q < 0 then 1 else 0) 24 = 4 := by
    decide
  exact ⟨hMean, hSync, hInt, fun h => by omega, fun h => by omega, hEx⟩

/-! ### Part B: Multi-Band Daily Aliasing & Subspace Separation -/

variable {F : Type} [OrderedField F]

/-- Single-band weighted sum of squared residuals for a 3-parameter harmonic fit
    `α + β * u_i + γ * v_i`. -/
def bandWSSR {N : Nat} (w y u v : Fin N → F) (α β γ : F) : F :=
  OF.finSum (fun i : Fin N =>
    let r := y i - (α + β * u i + γ * v i)
    w i * (r * r))

/-- **Theorem 11C (Multi-Band Daily-Alias Exact Subspace & WSSR Equivalence)**:
    In a multi-band survey with `B` bands where each band `b` is observed at fixed
    intraday phase `τ_b` (`t_{b,i} = n_{b,i} + τ_b`), shifting frequency by any
    nonzero integer `g = f + m` rotates band `b`'s `(cos, sin)` design columns by
    a band-constant orthogonal rotation `(c_b, s_b)` with `c_b² + s_b² = 1`:
    `u'_{b,i} = c_b u_{b,i} - s_b v_{b,i}`, `v'_{b,i} = s_b u_{b,i} + c_b v_{b,i}`.
    Under independent per-band harmonic fits `(α_b, β_b, γ_b)`:
    1. Every band's 3D fitted predictor is reproduced POINTWISE identically by an
       explicit inverse-rotated parameter triple `(α_b, c_b β_b + s_b γ_b, -s_b β_b + c_b γ_b)`,
       and symmetrically every alias fit is reproduced by `(α_b, c_b β'_b - s_b γ'_b, s_b β'_b + c_b γ'_b)`.
    2. Across ALL `B` bands, arbitrary weights `w_{b,i}`, and arbitrary observations
       `y_{b,i}`, the total multi-band weighted least-squares residual sets of `f` and
       `g = f + m` are **IDENTICAL** (even when the merged spectral window cancels!). -/
theorem thm11c_multiband_daily_alias_subspace_equivalence
    {B : Nat} (N : Fin B → Nat)
    (c s : Fin B → F) (hrot : ∀ b, c b * c b + s b * s b = 1)
    (w y u v : (b : Fin B) → Fin (N b) → F) :
    let u' := fun (b : Fin B) (i : Fin (N b)) => c b * u b i - s b * v b i
    let v' := fun (b : Fin B) (i : Fin (N b)) => s b * u b i + c b * v b i
    let totalWSSR_f := fun (α β γ : Fin B → F) =>
      OF.finSum (fun b : Fin B => bandWSSR (w b) (y b) (u b) (v b) (α b) (β b) (γ b))
    let totalWSSR_g := fun (α β γ : Fin B → F) =>
      OF.finSum (fun b : Fin B => bandWSSR (w b) (y b) (u' b) (v' b) (α b) (β b) (γ b))
    -- (1) Forward bijective map: every f-fit has exact equal-WSSR g-fit
    (∀ α β γ : Fin B → F,
      let β' := fun b => c b * β b - s b * γ b
      let γ' := fun b => s b * β b + c b * γ b
      (∀ b i, α b + β' b * u' b i + γ' b * v' b i = α b + β b * u b i + γ b * v b i) ∧
      totalWSSR_g α β' γ' = totalWSSR_f α β γ)
    -- (2) Backward bijective map: every g-fit has exact equal-WSSR f-fit
    ∧ (∀ α' β' γ' : Fin B → F,
      let β := fun b => c b * β' b + s b * γ' b
      let γ := fun b => -s b * β' b + c b * γ' b
      (∀ b i, α' b + β b * u b i + γ b * v b i = α' b + β' b * u' b i + γ' b * v' b i) ∧
      totalWSSR_f α' β γ = totalWSSR_g α' β' γ') := by
  intro u' v' totalWSSR_f totalWSSR_g
  constructor
  · intro α β γ
    dsimp only
    have hpt : ∀ (b : Fin B) (i : Fin (N b)),
        α b + (c b * β b - s b * γ b) * u' b i + (s b * β b + c b * γ b) * v' b i =
        α b + β b * u b i + γ b * v b i := by
      intro b i
      have hr := hrot b
      show α b + (c b * β b - s b * γ b) * (c b * u b i - s b * v b i) +
           (s b * β b + c b * γ b) * (s b * u b i + c b * v b i) = _
      grind
    refine ⟨hpt, ?_⟩
    apply OF.finSum_eq_of_eq
    intro b
    unfold bandWSSR
    apply OF.finSum_eq_of_eq
    intro i
    dsimp only
    rw [hpt b i]
  · intro α' β' γ'
    dsimp only
    have hpt : ∀ (b : Fin B) (i : Fin (N b)),
        α' b + (c b * β' b + s b * γ' b) * u b i + (-s b * β' b + c b * γ' b) * v b i =
        α' b + β' b * u' b i + γ' b * v' b i := by
      intro b i
      have hr := hrot b
      show α' b + (c b * β' b + s b * γ' b) * u b i + (-s b * β' b + c b * γ' b) * v b i =
        α' b + β' b * (c b * u b i - s b * v b i) + γ' b * (s b * u b i + c b * v b i)
      grind
    refine ⟨hpt, ?_⟩
    apply OF.finSum_eq_of_eq
    intro b
    unfold bandWSSR
    apply OF.finSum_eq_of_eq
    intro i
    dsimp only
    rw [hpt b i]

/-- **Theorem 11D (Subspace-Separation Noise Margin for True vs. Alias Frequency)**:
    Let `s ∈ V_f` be a pure signal in the true harmonic subspace `V_f`, let `u = (I - P_g) s`
    be its irreducible residual orthogonal to the alias subspace `V_g`, and decompose
    whitened noise `e = e_in + e_out` where `e_in ∈ V_f + V_g` and `e_out ⊥ (V_f + V_g)`.
    Let `rf_in = (I - P_f) e_in` and `rg_in = (I - P_g) e_in` be the in-space noise residuals,
    so the full residuals are `r_f = rf_in + e_out` and `r_g = (u + rg_in) + e_out`.
    Assume:
    1. Orthogonal complement `e_out` is orthogonal to `rf_in` and `u + rg_in`;
    2. Contraction of orthogonal projections: `‖rf_in‖² ≤ ‖e_in‖²` and `‖rg_in‖² ≤ ‖e_in‖²`;
    3. Principal-angle separation lower bound: `δ * ‖s‖² ≤ ‖u‖²` (`δ ≥ 0`);
    4. Sum-space noise margin condition (`‖e_in‖ < √δ ‖s‖ / 2`, sqrt-free squared form):
       `4 * ‖e_in‖² < δ * ‖s‖²`.
    Then:
    - `‖e_out‖²` cancels identically from `‖r_g‖² - ‖r_f‖²`;
    - The true-frequency residual energy is STRICTLY smaller than the alias residual energy:
      `‖r_f‖² < ‖r_g‖²`! -/
theorem thm11d_subspace_separation_noise_margin
    {N : Nat} (s u e_in e_out rf_in rg_in : Fin N → F) (δ : F)
    (horth_f : OF.dot rf_in e_out = 0)
    (horth_g : OF.dot (fun i => u i + rg_in i) e_out = 0)
    (hcontr_f : OF.normSq rf_in ≤ OF.normSq e_in)
    (hcontr_g : OF.normSq rg_in ≤ OF.normSq e_in)
    (hsep : δ * OF.normSq s ≤ OF.normSq u)
    (hmargin : 4 * OF.normSq e_in < δ * OF.normSq s) :
    let rf := fun i => rf_in i + e_out i
    let rg := fun i => (u i + rg_in i) + e_out i
    -- (1) Exact e_out cancellation in residual energy difference
    OF.normSq rg - OF.normSq rf = OF.normSq (fun i => u i + rg_in i) - OF.normSq rf_in
    -- (2) Strict true-candidate dominance: ‖r_f‖² < ‖r_g‖²
    ∧ OF.normSq rf < OF.normSq rg := by
  intro rf rg
  -- Helper: Pythagoras for orthogonal vectors
  have hpyth : ∀ (a b : Fin N → F), OF.dot a b = 0 →
      OF.normSq (fun i => a i + b i) = OF.normSq a + OF.normSq b := by
    intro a b hab
    unfold OF.normSq
    have hdot : OF.dot (fun i => a i + b i) (fun i => a i + b i) =
        OF.dot a a + 2 * OF.dot a b + OF.dot b b := by
      unfold OF.dot
      have hpt : ∀ i, (a i + b i) * (a i + b i) = (a i * a i + 2 * (a i * b i)) + b i * b i := by
        intro i; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add, OF.finSum_mul_left 2]
    rw [hdot, hab]; grind
  have hrf_sq : OF.normSq rf = OF.normSq rf_in + OF.normSq e_out := hpyth rf_in e_out horth_f
  have hrg_sq : OF.normSq rg = OF.normSq (fun i => u i + rg_in i) + OF.normSq e_out :=
    hpyth (fun i => u i + rg_in i) e_out horth_g
  have hCancel : OF.normSq rg - OF.normSq rf =
      OF.normSq (fun i => u i + rg_in i) - OF.normSq rf_in := by
    rw [hrg_sq, hrf_sq]; grind
  -- Show OF.normSq rf_in < OF.normSq (u + rg_in) using Cauchy-Schwarz (zero sqrt!)
  have hstrict_in : OF.normSq rf_in < OF.normSq (fun i => u i + rg_in i) := by
    have hexp : OF.normSq (fun i => u i + rg_in i) =
        OF.normSq u + 2 * OF.dot u rg_in + OF.normSq rg_in := by
      unfold OF.normSq OF.dot
      have hpt : ∀ i, (u i + rg_in i) * (u i + rg_in i) =
          (u i * u i + 2 * (u i * rg_in i)) + rg_in i * rg_in i := by intro i; grind
      rw [OF.finSum_eq_of_eq hpt, OF.finSum_add, OF.finSum_add, OF.finSum_mul_left 2]
    have hcs : OF.dot u rg_in * OF.dot u rg_in ≤ OF.normSq u * OF.normSq rg_in :=
      OF.cauchy_schwarz u rg_in
    have he_nn : 0 ≤ OF.normSq e_in := OF.normSq_nonneg e_in
    have hrf_nn : 0 ≤ OF.normSq rf_in := OF.normSq_nonneg rf_in
    have hrg_nn : 0 ≤ OF.normSq rg_in := OF.normSq_nonneg rg_in
    have hu_gt : 4 * OF.normSq e_in < OF.normSq u := by grind
    have hu_pos : 0 < OF.normSq u := by grind
    -- Pure scalar lemma: if 4E < U, 0 ≤ A ≤ E, 0 ≤ B ≤ E, d² ≤ U B, then A < U + 2 d + B!
    have hscalar : ∀ (U E A B d : F),
        0 ≤ E → 0 ≤ A → A ≤ E → 0 ≤ B → B ≤ E → 4 * E < U → d * d ≤ U * B →
        A < U + 2 * d + B := by
      intro U E A B d hE hA hAE hB hBE h4EU hd
      -- Need U + B - A > -2 d. Since U > 4E ≥ E + A - B (wait: U + B - A > 3E + B ≥ 0),
      -- it suffices to show (U + B - A)² > 4 d²!
      have hgap_pos : 0 < U + B - A := by grind
      by_cases hd_nn : 0 ≤ d
      · grind
      · -- d < 0: compare (U + B - A)² against 4 U B ≥ 4 d²
        -- Note (U + B - A)² - 4 U B = (U - B)² - 2 A (U + B) + A²
        -- Since U > 4E ≥ 4A and U > 4E ≥ 4B:
        -- (U + B - A) ≥ U - E > (3/4) U, wait even tighter:
        -- (U + B - A) - 2*sqrt(UB): directly check (U + B - A)² - 4 U B!
        -- Wait: (U - B - A)² + 4 B (U - B - A)... simpler:
        -- U + B - A ≥ U - E + B. Let t = U - 4 E > 0, so U = 4 E + t.
        -- (U + B - A)² - 4 U B = (4E + t + B - A)² - 4(4E + t) B
        --   = (t + (4E - A - B))² + 4(4E + t)B? Let's expand:
        -- (U + B - A)² - 4 U B
        --   = (U - B)² - 2 A U - 2 A B + A²
        --   = U (U - 2 B - 2 A) + (B - A)²
        -- WHOA!! LOOK AT THAT IDENTITY:
        --   (U + B - A)² - 4 U B = U * (U - 2 B - 2 A) + (B - A)² !!
        -- Since A ≤ E and B ≤ E, 2 B + 2 A ≤ 4 E < U, so U - 2 B - 2 A > 0!!
        -- AND U > 0 AND (B - A)² ≥ 0!!
        -- THEREFORE (U + B - A)² > 4 U B ≥ 4 d² = (-2 d)²!!
        have hid : (U + B - A) * (U + B - A) - 4 * U * B =
            U * (U - 2 * B - 2 * A) + (B - A) * (B - A) := by grind
        have hpos1 : 0 < U * (U - 2 * B - 2 * A) := OF.mul_pos (by grind) (by grind)
        have hnn2 : 0 ≤ (B - A) * (B - A) := OF.sq_nonneg (B - A)
        have hsq_gt : 4 * (d * d) < (U + B - A) * (U + B - A) := by grind
        have hneg2d : 0 < -2 * d := by grind
        -- If U + B - A ≤ -2 d then (U + B - A)² ≤ 4 d², contradiction!
        by_cases hwin : -2 * d < U + B - A
        · grind
        · exfalso
          have hle : U + B - A ≤ -2 * d := by grind
          have h1 := OF.mul_le_mul_of_nonneg_left hle (by grind : 0 ≤ U + B - A)
          have h2 := OF.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ -2 * d)
          grind
    rw [hexp]
    exact hscalar (OF.normSq u) (OF.normSq e_in) (OF.normSq rf_in) (OF.normSq rg_in)
      (OF.dot u rg_in) he_nn hrf_nn hcontr_f hrg_nn hcontr_g hu_gt hcs
  exact ⟨hCancel, by grind⟩

/-- **Theorem 11E (Blind-Phase Existence for 1 Observation & Exact 2-Observation Elimination Iff)**:
    For a fixed nonzero amplitude `A ≠ 0` and unknown signal phase `(c_φ, s_φ)` on the
    unit circle `c_φ² + s_φ² = 1`, each additional same-band observation at time `t_i`
    yields discrepancy `Δ_i(c_φ, s_φ) = 2 * A * r_i * (s_i * c_φ + c_i * s_φ)`
    where `r_i = sin(π m (t_i - τ_b))` and `(c_i, s_i) = (cos θ_i, sin θ_i)` (`c_i² + s_i² = 1`,
    with `θ_2 - θ_1 = π (f + g)(t_2 - t_1)`). Then:
    1. **Single-Observation Blind Phase Always Exists**: For ANY pre-selected time `t_1`,
       `(c_φ, s_φ) = (c_1, -s_1)` lies on the unit circle (`c_φ² + s_φ² = 1`) and
       satisfies `Δ_1(c_φ, s_φ) = 0`.
    2. **Exact Two-Observation Elimination Iff**: There is NO blind phase on the unit circle
       (i.e. `∀ c_φ s_φ, c_φ² + s_φ² = 1 → Δ_1 = 0 → Δ_2 = 0 → False`)
       **IF AND ONLY IF** `r_1 ≠ 0 ∧ r_2 ≠ 0 ∧ s_1 * c_2 - c_1 * s_2 ≠ 0`
       (corresponding to `m(t_1 - τ_b) ∉ ℤ`, `m(t_2 - τ_b) ∉ ℤ`, and `(f + g)(t_2 - t_1) ∉ ℤ`)! -/
theorem thm11e_blind_phase_single_and_two_obs_iff
    (A r1 r2 c1 s1 c2 s2 : F) (hA : A ≠ 0)
    (hu1 : c1 * c1 + s1 * s1 = 1) (hu2 : c2 * c2 + s2 * s2 = 1) :
    let Δ1 := fun cφ sφ : F => 2 * A * r1 * (s1 * cφ + c1 * sφ)
    let Δ2 := fun cφ sφ : F => 2 * A * r2 * (s2 * cφ + c2 * sφ)
    -- (1) A single pre-selected observation always admits a unit-circle blind phase
    (∃ cφ sφ : F, cφ * cφ + sφ * sφ = 1 ∧ Δ1 cφ sφ = 0)
    -- (2) Two same-band observations eliminate all blind phases iff r1 ≠ 0 ∧ r2 ≠ 0 ∧ sin(θ1 - θ2) ≠ 0
    ∧ ((∀ cφ sφ : F, cφ * cφ + sφ * sφ = 1 → Δ1 cφ sφ = 0 → Δ2 cφ sφ = 0 → False) ↔
        (r1 ≠ 0 ∧ r2 ≠ 0 ∧ s1 * c2 - c1 * s2 ≠ 0)) := by
  intro Δ1 Δ2
  constructor
  · exact ⟨c1, -s1, by grind, by show 2 * A * r1 * (s1 * c1 + c1 * (-s1)) = 0; grind⟩
  · constructor
    · intro hno
      refine ⟨?_, ?_, ?_⟩
      · intro hr1
        -- Pick blind phase (c2, -s2) for obs 2; obs 1 vanishes because r1 = 0
        exact hno c2 (-s2) (by grind) (by show 2 * A * r1 * _ = 0; rw [hr1]; grind)
          (by show 2 * A * r2 * (s2 * c2 + c2 * (-s2)) = 0; grind)
      · intro hr2
        -- Pick blind phase (c1, -s1) for obs 1; obs 2 vanishes because r2 = 0
        exact hno c1 (-s1) (by grind)
          (by show 2 * A * r1 * (s1 * c1 + c1 * (-s1)) = 0; grind)
          (by show 2 * A * r2 * _ = 0; rw [hr2]; grind)
      · intro hdet
        -- Pick blind phase (c1, -s1) for obs 1; s2 * c1 + c2 * (-s1) = -(s1 * c2 - c1 * s2) = 0!
        exact hno c1 (-s1) (by grind)
          (by show 2 * A * r1 * (s1 * c1 + c1 * (-s1)) = 0; grind)
          (by show 2 * A * r2 * (s2 * c1 + c2 * (-s1)) = 0; grind)
    · rintro ⟨hr1, hr2, hdet⟩ cφ sφ hunit h1 h2
      have hlin1 : s1 * cφ + c1 * sφ = 0 := by
        have h1' : 2 * A * r1 * (s1 * cφ + c1 * sφ) = 0 := h1
        have hnz : 2 * A * r1 ≠ 0 := by
          intro hz
          have h2A : 2 * A ≠ 0 := by grind
          grind
        grind
      have hlin2 : s2 * cφ + c2 * sφ = 0 := by
        have h2' : 2 * A * r2 * (s2 * cφ + c2 * sφ) = 0 := h2
        have hnz : 2 * A * r2 ≠ 0 := by
          intro hz
          have h2A : 2 * A ≠ 0 := by grind
          grind
        grind
      -- Cramer's rule: det * cφ = 0 and det * sφ = 0, contradicting cφ² + sφ² = 1!
      have hc0 : (s1 * c2 - c1 * s2) * cφ = 0 := by grind
      have hs0 : (s1 * c2 - c1 * s2) * sφ = 0 := by grind
      have hsq0 : (s1 * c2 - c1 * s2) * (s1 * c2 - c1 * s2) * (cφ * cφ + sφ * sφ) = 0 := by grind
      rw [hunit] at hsq0
      have hpos : 0 < (s1 * c2 - c1 * s2) * (s1 * c2 - c1 * s2) := OF.sq_pos hdet
      grind

end Paper11
end FormalProofs
