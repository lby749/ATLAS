/-
  FormalProofs/Paper8_AMR_HeisenbergWeyl.lean
  Zero-axiom, zero-sorry Lean 4 formal proofs for Paper 8:
  "Causal Mechanistic Anatomy and Discrete Heisenberg-Weyl Gauge-Equivariant
   Architectures for Deep Automatic Modulation Recognition"
  (CommSignal_MechInterp_2026/paper/main.tex, Propositions 2 & 3, Eqs. 4-7).

  Key formal theorems proved over any linearly ordered field `[OrderedField F]`:
  1. `thm8a_multilag_conjugate_and_wk_invariance` (Prop. 2(i)-(ii)):
     Exact `R_+ × U(1) × T_CFO` RMS power scaling, ideal `ε = 0` entry gain
     cancellation, multi-lag conjugate magnitude invariance `|d_τ[n]|`, and
     Wiener-Khinchin coherence magnitude invariance `|R(τ)|`.
  2. `thm8b_weyl_gauge_link_covariance` (Prop. 3(i)-(ii), Eq. 5):
     Exact covariance `C1' = uw * C1`, modulus invariance `|C1'| = |C1|`, and
     regularized link covariance `U' = uw * U` (holds for ALL `ε ≥ 0`, not
     just `ε = 0`!) plus signed-power transform `conj(U')^τ = uw^(-τ) * conj(U)^τ`.
  3. `thm8c_weyl_gauge_conv1d_and_primitives` (Prop. 3(ii), Eq. 6):
     Exact `u0 * uw^t` covariance of `WeylGaugeConv1d` (for arbitrary integer
     kernel taps `τ_k ∈ ℤ` and any `ε ≥ 0` link), zero padding, arbitrary polar
     radial nonlinearities (`ComplexRMSNorm`, `ModGELU`), bias-free `ComplexLinear`,
     and stride-`s` downsampling (`ω_{ℓ+1} = s * ω_ℓ`).
  4. `thm8d_weyl_modulus_attention_and_readout` (Prop. 3(ii)-(iii), Eq. 7):
     Exact Hermitian transform `H'_{t,t'} = uw^(t'-t) * H_{t,t'}`, exact modulus
     invariance `|H'| = |H|`, estimator-free parallel-transport self-attention
     covariance `O'_t = u0 * uw^t * O_t` (for ALL `ε ≥ 0`, even when `H_{t,t'} = 0`!),
     and exact terminal invariant readout (`|Z_t|`, lag-1 pooled modulus).
  5. `thm8e_eps_agc_boundary_obstruction` (Prop. 3 finite-precision boundary):
     Formal proof that nonzero `ε > 0` in entry RMS normalization strictly breaks
     exact `γ`-invariance whenever `γ ≠ 1` and `r ≠ 0`, isolating WHY gain
     attenuation `γ → 0` requires `γ² P ≫ ε` while `(u0, uw)` phase equivariance
     holds identically for every `ε ≥ 0`.
-/

import FormalProofs.ComplexAlg

namespace FormalProofs
namespace Paper8

open ComplexAlg

variable {F : Type} [OrderedField F]

/-- 3D RF impairment group action `g = (γ, u0, uw) ∈ R_+ × U(1) × T_CFO` (Eq. 4):
    `(g · r)[n] = γ * u0 * uw^n * r[n]`. -/
def grfAction (γ : F) (u0 uw : ComplexF F) (r : Int → ComplexF F) (n : Int) : ComplexF F :=
  cSmul γ (cMul (cMul u0 (cPowInt uw n)) (r n))

/-- Covariant complex vector-bundle section action `Z'_t = u0 * uw^t * Z_t`. -/
def fiberAct (u0 uw : ComplexF F) (t : Int) (z : ComplexF F) : ComplexF F :=
  cMul (cMul u0 (cPowInt uw t)) z

/-- Helper: phase factor simplification for adjacent/lagged fiber products. -/
theorem fiberAct_mul_conj {u0 uw : ComplexF F} (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (t1 t2 : Int) (a b : ComplexF F) :
    cMul (fiberAct u0 uw t1 a) (cConj (fiberAct u0 uw t2 b)) =
      cMul (cPowInt uw (t1 - t2)) (cMul a (cConj b)) := by
  unfold fiberAct
  rw [cConj_mul, cConj_mul]
  -- Simplify (u0 * uw^t1 * a) * (conj u0 * conj (uw^t2) * conj b)
  have h0 : cMul (cMul u0 (cPowInt uw t1)) (cMul (cConj u0) (cConj (cPowInt uw t2))) =
      cPowInt uw (t1 - t2) := by
    rw [cMul_four_swap, cUnit_mul_conj hu0, cOne_mul, ← cPowInt_sub huw t1 t2]
  calc cMul (cMul (cMul u0 (cPowInt uw t1)) a)
            (cMul (cMul (cConj u0) (cConj (cPowInt uw t2))) (cConj b))
      = cMul (cMul (cMul u0 (cPowInt uw t1)) (cMul (cConj u0) (cConj (cPowInt uw t2))))
             (cMul a (cConj b)) := cMul_four_swap _ _ _ _
    _ = cMul (cPowInt uw (t1 - t2)) (cMul a (cConj b)) := by rw [h0]

/-- **Theorem 8A (Paper 8, Proposition 2(i)–(ii))**:
    Under the 3D RF impairment action `r'[n] = γ * u0 * uw^n * r[n]` with `γ > 0`
    and `|u0| = |uw| = 1`:
    1. Mean frame power scales as `P(r') = γ² * P(r)`.
    2. Ideal `ε = 0` RMS normalization cancels `γ` identically:
       `z'[n] = u0 * uw^n * z[n]`.
    3. Every multi-lag conjugate product `d_τ[n] = z[n] * conj(z[n - τ])` transforms
       as `d'_τ[n] = uw^τ * d_τ[n]`, so its squared magnitude `|d_τ[n]|²` is strictly
       invariant to `(γ, u0, uw)`.
    4. Every Wiener-Khinchin lag-`τ` autocorrelation `R(τ) = ∑_i z[n_i + τ] conj(z[n_i])`
       transforms as `R'(τ) = uw^τ * R(τ)`, so `|R(τ)|²` is strictly invariant. -/
theorem thm8a_multilag_conjugate_and_wk_invariance
    {L M : Nat} (γ : F) (hγ : 0 < γ)
    (u0 uw : ComplexF F) (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (r : Int → ComplexF F)
    (sP : F) (hsP : 0 < sP) :
    let r' := grfAction γ u0 uw r
    let P_r := OF.finSum (fun n : Fin L => cNormSq (r (n.val : Int)))
    let P_r' := OF.finSum (fun n : Fin L => cNormSq (r' (n.val : Int)))
    let z := fun n : Int => cSmul (1 / sP) (r n)
    let z' := fun n : Int => cSmul (1 / (γ * sP)) (r' n)
    -- (1) Exact frame energy scaling
    P_r' = (γ * γ) * P_r
    -- (2) Exact RMS gain cancellation (ε = 0)
    ∧ (∀ n : Int, z' n = fiberAct u0 uw n (z n))
    -- (3) Multi-lag conjugate transform & strict modulus invariance
    ∧ (∀ (n τ : Int),
        cMul (z' n) (cConj (z' (n - τ))) =
          cMul (cPowInt uw τ) (cMul (z n) (cConj (z (n - τ))))
        ∧ cNormSq (cMul (z' n) (cConj (z' (n - τ)))) =
          cNormSq (cMul (z n) (cConj (z (n - τ)))))
    -- (4) Wiener-Khinchin coherence strict invariance for arbitrary sample list
    ∧ (∀ (τ : Int) (idx : Fin M → Int),
        let R := cFinSum (fun i => cMul (z (idx i + τ)) (cConj (z (idx i))))
        let R' := cFinSum (fun i => cMul (z' (idx i + τ)) (cConj (z' (idx i))))
        R' = cMul (cPowInt uw τ) R ∧ cNormSq R' = cNormSq R) := by
  intro r' P_r P_r' z z'
  -- Part (1): P_r' = γ² * P_r
  have h1 : P_r' = (γ * γ) * P_r := by
    show OF.finSum (fun n : Fin L => cNormSq (grfAction γ u0 uw r (n.val : Int))) =
      (γ * γ) * OF.finSum (fun n : Fin L => cNormSq (r (n.val : Int)))
    rw [← OF.finSum_mul_left]
    apply OF.finSum_eq_of_eq
    intro n
    unfold grfAction
    rw [cNormSq_smul, cNormSq_unit_mul (cIsUnit_mul hu0 (cPowInt_unit huw _))]
  -- Part (2): z' n = fiberAct u0 uw n (z n)
  have h2 : ∀ n : Int, z' n = fiberAct u0 uw n (z n) := by
    intro n
    show cSmul (1 / (γ * sP)) (cSmul γ (cMul (cMul u0 (cPowInt uw n)) (r n))) =
      cMul (cMul u0 (cPowInt uw n)) (cSmul (1 / sP) (r n))
    rw [cSmul_smul, cSmul_mul_right]
    have hcoeff : (1 / (γ * sP)) * γ = 1 / sP := by
      have hγ0 : γ ≠ 0 := by grind
      have hs0 : sP ≠ 0 := by grind
      grind
    rw [hcoeff]
  -- Part (3): multi-lag conjugate invariance
  have h3 : ∀ (n τ : Int),
      cMul (z' n) (cConj (z' (n - τ))) =
        cMul (cPowInt uw τ) (cMul (z n) (cConj (z (n - τ))))
      ∧ cNormSq (cMul (z' n) (cConj (z' (n - τ)))) =
        cNormSq (cMul (z n) (cConj (z (n - τ)))) := by
    intro n τ
    rw [h2 n, h2 (n - τ), fiberAct_mul_conj hu0 huw n (n - τ)]
    have hsub : n - (n - τ) = τ := by omega
    rw [hsub]
    refine ⟨rfl, ?_⟩
    rw [cNormSq_unit_mul (cPowInt_unit huw τ)]
  -- Part (4): Wiener-Khinchin coherence invariance
  have h4 : ∀ (τ : Int) (idx : Fin M → Int),
      let R := cFinSum (fun i => cMul (z (idx i + τ)) (cConj (z (idx i))))
      let R' := cFinSum (fun i => cMul (z' (idx i + τ)) (cConj (z' (idx i))))
      R' = cMul (cPowInt uw τ) R ∧ cNormSq R' = cNormSq R := by
    intro τ idx
    dsimp only
    have hR : cFinSum (fun i => cMul (z' (idx i + τ)) (cConj (z' (idx i)))) =
        cMul (cPowInt uw τ) (cFinSum (fun i => cMul (z (idx i + τ)) (cConj (z (idx i))))) := by
      rw [← cFinSum_mul_left]
      apply cFinSum_congr
      intro i
      rw [h2 (idx i + τ), h2 (idx i), fiberAct_mul_conj hu0 huw (idx i + τ) (idx i)]
      have hsub : (idx i + τ) - idx i = τ := by omega
      rw [hsub]
    refine ⟨hR, ?_⟩
    rw [hR, cNormSq_unit_mul (cPowInt_unit huw τ)]
  exact ⟨h1, h2, h3, h4⟩

/-- Multi-channel lag-1 Kay correlation (numerator of Eq. 5):
    `C1(Z) = ∑_{t=0}^{T-1} ∑_{c=0}^{C-1} Z_{t+1,c} * conj(Z_{t,c})`. -/
def lag1Corr {T C : Nat} (Z : Int → Fin C → ComplexF F) : ComplexF F :=
  cFinSum (fun t : Fin T =>
    cFinSum (fun c : Fin C => cMul (Z ((t.val : Int) + 1) c) (cConj (Z (t.val : Int) c))))

/-- **Theorem 8B (Paper 8, Proposition 3(i)–(ii), Eq. 5)**:
    Exact multi-channel lag-1 gauge connection covariance — holds for ALL `ε ≥ 0`!
    Under `Z'_{t,c} = u0 * uw^t * Z_{t,c}` (`|u0| = |uw| = 1`):
    1. `C1(Z') = uw * C1(Z)` identically.
    2. `|C1(Z')|² = |C1(Z)|²` identically.
    3. For ANY `|C1|`-dependent scalar normalization `invDenom` (such as `(|C1| + ε)⁻¹`
       for ANY `ε ≥ 0`), the gauge link `U = invDenom • C1(Z)` transforms covariantly
       as `U' = uw * U`.
    4. For every integer lag `τ ∈ ℤ`, the signed parallel-transport factor satisfies
       `conj(U')^τ = uw^(-τ) * conj(U)^τ` EVEN when `|U| < 1` (`ε > 0`). -/
theorem thm8b_weyl_gauge_link_covariance
    {T C : Nat} (u0 uw : ComplexF F) (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (Z : Int → Fin C → ComplexF F)
    (invDenom : F) :
    let Z' := fun (t : Int) (c : Fin C) => fiberAct u0 uw t (Z t c)
    let C1 := lag1Corr (T := T) Z
    let C1' := lag1Corr (T := T) Z'
    let U := cSmul invDenom C1
    let U' := cSmul invDenom C1'
    C1' = cMul uw C1
    ∧ cNormSq C1' = cNormSq C1
    ∧ U' = cMul uw U
    ∧ (∀ τ : Int, cPowInt (cConj U') τ = cMul (cPowInt uw (-τ)) (cPowInt (cConj U) τ)) := by
  intro Z' C1 C1' U U'
  have hC1 : C1' = cMul uw C1 := by
    show lag1Corr (T := T) Z' = cMul uw (lag1Corr (T := T) Z)
    unfold lag1Corr
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro t
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro c
    show cMul (fiberAct u0 uw ((t.val : Int) + 1) (Z ((t.val : Int) + 1) c))
              (cConj (fiberAct u0 uw (t.val : Int) (Z (t.val : Int) c))) =
      cMul uw (cMul (Z ((t.val : Int) + 1) c) (cConj (Z (t.val : Int) c)))
    rw [fiberAct_mul_conj hu0 huw]
    have h1 : ((t.val : Int) + 1) - (t.val : Int) = 1 := by omega
    rw [h1, cPowInt_one]
  have hNorm : cNormSq C1' = cNormSq C1 := by
    rw [hC1, cNormSq_unit_mul huw]
  have hU : U' = cMul uw U := by
    show cSmul invDenom C1' = cMul uw (cSmul invDenom C1)
    rw [hC1, cSmul_mul_right]
  have hPow : ∀ τ : Int, cPowInt (cConj U') τ = cMul (cPowInt uw (-τ)) (cPowInt (cConj U) τ) := by
    intro τ
    rw [hU, cConj_mul, cPowInt_cMul, ← cPowInt_conj, ← cPowInt_neg]
  exact ⟨hC1, hNorm, hU, hPow⟩

/-- **Theorem 8C (Paper 8, Proposition 3(ii), Eq. 6 & Block Induction Primitives)**:
    Every building block of `Weyl-FuFormer` and `Weyl-ResNet1D` preserves exact
    discrete Heisenberg-Weyl fiber covariance `Z'_t = u0 * uw^t * Z_t`:
    1. `WeylGaugeConv1d`: `Y_{t,o} = ∑_k ∑_c W_{k,o,c} * (conj(U)^{τ_k} * Z_{t + τ_k, c})`
       transforms as `Y'_{t,o} = u0 * uw^t * Y_{t,o}` for arbitrary integer offsets
       `τ_k ∈ ℤ` and any covariant link `U' = uw * U` (including `ε > 0`!).
    2. Zero padding preserves covariance (`fiberAct u0 uw t 0 = 0`).
    3. Any polar radial nonlinearity `φ(|z|²) • z` (`ComplexRMSNorm`, `ModGELU`)
       preserves exact covariance.
    4. Bias-free `ComplexLinear` preserves exact covariance.
    5. Stride-`s` downsampling `Z_down[t'] = Z[s * t']` preserves exact covariance
       with effective frequency `uw_next = uw^s`. -/
theorem thm8c_weyl_gauge_conv1d_and_primitives
    {K Cin Cout : Nat}
    (u0 uw U U' : ComplexF F) (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (hU : U' = cMul uw U)
    (Z : Int → Fin Cin → ComplexF F)
    (τ : Fin K → Int)
    (W : Fin K → Fin Cout → Fin Cin → ComplexF F)
    (Wlin : Fin Cout → Fin Cin → ComplexF F)
    (φ : F → F)
    (s : Nat) :
    let Z' := fun (t : Int) (c : Fin Cin) => fiberAct u0 uw t (Z t c)
    let Y := fun (t : Int) (o : Fin Cout) =>
      cFinSum (fun k : Fin K =>
        cFinSum (fun c : Fin Cin =>
          cMul (W k o c) (cMul (cPowInt (cConj U) (τ k)) (Z (t + τ k) c))))
    let Y' := fun (t : Int) (o : Fin Cout) =>
      cFinSum (fun k : Fin K =>
        cFinSum (fun c : Fin Cin =>
          cMul (W k o c) (cMul (cPowInt (cConj U') (τ k)) (Z' (t + τ k) c))))
    -- (1) WeylGaugeConv1d exact equivariance
    (∀ t o, Y' t o = fiberAct u0 uw t (Y t o))
    -- (2) Zero padding equivariance
    ∧ (∀ t, fiberAct u0 uw t cZero = cZero)
    -- (3) Polar radial nonlinearity (ModGELU) & channel-pooled ComplexRMSNorm equivariance
    ∧ (∀ t c, cSmul (φ (cNormSq (Z' t c))) (Z' t c) =
        fiberAct u0 uw t (cSmul (φ (cNormSq (Z t c))) (Z t c)))
    ∧ (∀ t c, cSmul (φ (OF.finSum (fun ch : Fin Cin => cNormSq (Z' t ch)))) (Z' t c) =
        fiberAct u0 uw t (cSmul (φ (OF.finSum (fun ch : Fin Cin => cNormSq (Z t ch)))) (Z t c)))
    -- (4) Bias-free ComplexLinear equivariance
    ∧ (∀ t o, cFinSum (fun c => cMul (Wlin o c) (Z' t c)) =
        fiberAct u0 uw t (cFinSum (fun c => cMul (Wlin o c) (Z t c))))
    -- (5) Stride-s downsampling equivariance with effective frequency uw^s
    ∧ (∀ t' c, Z' ((s : Int) * t') c = fiberAct u0 (cPowNat uw s) t' (Z ((s : Int) * t') c)) := by
  intro Z' Y Y'
  -- (1) WeylGaugeConv1d
  have hConv : ∀ t o, Y' t o = fiberAct u0 uw t (Y t o) := by
    intro t o
    show cFinSum (fun k => cFinSum (fun c =>
        cMul (W k o c) (cMul (cPowInt (cConj U') (τ k)) (fiberAct u0 uw (t + τ k) (Z (t + τ k) c))))) =
      cMul (cMul u0 (cPowInt uw t)) (cFinSum (fun k => cFinSum (fun c =>
        cMul (W k o c) (cMul (cPowInt (cConj U) (τ k)) (Z (t + τ k) c)))))
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro k
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro c
    -- Show conj(U')^(τ k) * (u0 * uw^(t + τ k) * Z) = (u0 * uw^t) * (conj(U)^(τ k) * Z)
    have hpt : cMul (cPowInt (cConj U') (τ k)) (fiberAct u0 uw (t + τ k) (Z (t + τ k) c)) =
        cMul (cMul u0 (cPowInt uw t)) (cMul (cPowInt (cConj U) (τ k)) (Z (t + τ k) c)) := by
      unfold fiberAct
      rw [hU, cConj_mul, cPowInt_cMul, ← cPowInt_conj, ← cPowInt_neg, cPowInt_add huw t (τ k)]
      -- Cancel uw^(-τ k) * uw^(τ k) = 1
      have hcancel : cMul (cPowInt uw (-τ k)) (cPowInt uw (τ k)) = cOne := by
        rw [← cPowInt_add huw]
        have hz : -τ k + τ k = 0 := by omega
        rw [hz, cPowInt_zero]
      -- Rearrange algebraically
      calc cMul (cMul (cPowInt uw (-τ k)) (cPowInt (cConj U) (τ k)))
                (cMul (cMul u0 (cMul (cPowInt uw t) (cPowInt uw (τ k)))) (Z (t + τ k) c))
          = cMul (cMul (cPowInt uw (-τ k)) (cPowInt uw (τ k)))
                 (cMul (cMul u0 (cPowInt uw t)) (cMul (cPowInt (cConj U) (τ k)) (Z (t + τ k) c))) := by
            apply cExt <;> simp [cMul] <;> grind
        _ = cMul (cMul u0 (cPowInt uw t)) (cMul (cPowInt (cConj U) (τ k)) (Z (t + τ k) c)) := by
            rw [hcancel, cOne_mul]
    rw [hpt]
    -- Commute W k o c past (u0 * uw^t)
    rw [← cMul_assoc, cMul_comm (W k o c) (cMul u0 (cPowInt uw t)), cMul_assoc]
  -- (2) Zero padding
  have hZero : ∀ t, fiberAct u0 uw t cZero = cZero := by
    intro t; exact cMul_zero _
  -- (3a) Pointwise polar radial nonlinearity (ModGELU)
  have hPolar : ∀ t c, cSmul (φ (cNormSq (Z' t c))) (Z' t c) =
      fiberAct u0 uw t (cSmul (φ (cNormSq (Z t c))) (Z t c)) := by
    intro t c
    show cSmul (φ (cNormSq (fiberAct u0 uw t (Z t c)))) (fiberAct u0 uw t (Z t c)) =
      fiberAct u0 uw t (cSmul (φ (cNormSq (Z t c))) (Z t c))
    unfold fiberAct
    rw [cNormSq_unit_mul (cIsUnit_mul hu0 (cPowInt_unit huw t)), cSmul_mul_right]
  -- (3b) Channel-pooled ComplexRMSNorm equivariance
  have hRMS : ∀ t c, cSmul (φ (OF.finSum (fun ch : Fin Cin => cNormSq (Z' t ch)))) (Z' t c) =
      fiberAct u0 uw t (cSmul (φ (OF.finSum (fun ch : Fin Cin => cNormSq (Z t ch)))) (Z t c)) := by
    intro t c
    have hsum : OF.finSum (fun ch : Fin Cin => cNormSq (Z' t ch)) =
        OF.finSum (fun ch : Fin Cin => cNormSq (Z t ch)) := by
      apply OF.finSum_eq_of_eq
      intro ch
      show cNormSq (fiberAct u0 uw t (Z t ch)) = cNormSq (Z t ch)
      unfold fiberAct
      rw [cNormSq_unit_mul (cIsUnit_mul hu0 (cPowInt_unit huw t))]
    rw [hsum]
    show cSmul _ (fiberAct u0 uw t (Z t c)) = fiberAct u0 uw t (cSmul _ (Z t c))
    unfold fiberAct
    rw [cSmul_mul_right]
  -- (4) Bias-free ComplexLinear
  have hLin : ∀ t o, cFinSum (fun c => cMul (Wlin o c) (Z' t c)) =
      fiberAct u0 uw t (cFinSum (fun c => cMul (Wlin o c) (Z t c))) := by
    intro t o
    unfold fiberAct
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro c
    show cMul (Wlin o c) (cMul (cMul u0 (cPowInt uw t)) (Z t c)) =
      cMul (cMul u0 (cPowInt uw t)) (cMul (Wlin o c) (Z t c))
    rw [← cMul_assoc, cMul_comm (Wlin o c), cMul_assoc]
  -- (5) Stride-s downsampling
  have hStride : ∀ t' c, Z' ((s : Int) * t') c =
      fiberAct u0 (cPowNat uw s) t' (Z ((s : Int) * t') c) := by
    intro t' c
    show fiberAct u0 uw ((s : Int) * t') (Z ((s : Int) * t') c) =
      fiberAct u0 (cPowNat uw s) t' (Z ((s : Int) * t') c)
    unfold fiberAct
    rw [cPowInt_mul_nat uw s t']
  exact ⟨hConv, hZero, hPolar, hRMS, hLin, hStride⟩

/-- **Theorem 8D (Paper 8, Proposition 3(ii)–(iii), Eq. 7 & Terminal Readout)**:
    Estimator-free parallel-transport self-attention (`WeylModulusAttention`) and
    terminal invariant readout:
    1. Hermitian inner product `H_{t,t'} = Q_t† K_{t'}` transforms strictly as
       `H'_{t,t'} = uw^(t' - t) * H_{t,t'}`.
    2. Modulus squared `|H'_{t,t'}|² = |H_{t,t'}|²` is strictly invariant (hence
       softmax attention weights `A_{t,t'}` depending only on `|H|` and `|t - t'|`
       are strictly invariant).
    3. For ANY invariant scalar normalization `invDenom_{t,t'}` (e.g. `(|H_{t,t'}| + ε)⁻¹`
       for ANY `ε ≥ 0`, including `H_{t,t'} = 0`!), the transported value term
       `conj(U_{t,t'}) * V_{t'}` and full attention output `O_t = ∑_{t'} A_{t,t'} conj(U_{t,t'}) V_{t'}`
       transform strictly covariantly as `O'_t = u0 * uw^t * O_t`.
    4. Terminal fiber readout invariants `|Z_{t,c}|²` and lag-1 pooled channel
       magnitude `|∑_t Z_{t+1,c} conj(Z_{t,c})|²` are strictly invariant. -/
theorem thm8d_weyl_modulus_attention_and_readout
    {T d C : Nat} (u0 uw : ComplexF F) (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (Q K V : Fin T → Fin d → ComplexF F)
    (A : Fin T → Fin T → F)
    (invDenom : Fin T → Fin T → F)
    (Zout : Fin (T + 1) → Fin C → ComplexF F) :
    let Q' := fun (t : Fin T) (i : Fin d) => fiberAct u0 uw (t.val : Int) (Q t i)
    let K' := fun (t : Fin T) (i : Fin d) => fiberAct u0 uw (t.val : Int) (K t i)
    let V' := fun (t : Fin T) (i : Fin d) => fiberAct u0 uw (t.val : Int) (V t i)
    let H := fun (t t' : Fin T) => cHermDot (Q t) (K t')
    let H' := fun (t t' : Fin T) => cHermDot (Q' t) (K' t')
    let Ubar := fun (t t' : Fin T) => cSmul (invDenom t t') (cConj (H t t'))
    let Ubar' := fun (t t' : Fin T) => cSmul (invDenom t t') (cConj (H' t t'))
    let O := fun (t : Fin T) (i : Fin d) =>
      cFinSum (fun t' : Fin T => cSmul (A t t') (cMul (Ubar t t') (V t' i)))
    let O' := fun (t : Fin T) (i : Fin d) =>
      cFinSum (fun t' : Fin T => cSmul (A t t') (cMul (Ubar' t t') (V' t' i)))
    let Zout' := fun (t : Fin (T + 1)) (c : Fin C) => fiberAct u0 uw (t.val : Int) (Zout t c)
    -- (1) Exact Hermitian inner product transform
    (∀ t t', H' t t' = cMul (cPowInt uw ((t'.val : Int) - (t.val : Int))) (H t t'))
    -- (2) Exact modulus invariance
    ∧ (∀ t t', cNormSq (H' t t') = cNormSq (H t t'))
    -- (3) Exact estimator-free parallel-transport attention equivariance
    ∧ (∀ t i, O' t i = fiberAct u0 uw (t.val : Int) (O t i))
    -- (4) Exact terminal readout invariance (token modulus & channel lag-1 pooled modulus)
    ∧ (∀ t c, cNormSq (Zout' t c) = cNormSq (Zout t c))
    ∧ (∀ c : Fin C,
        cNormSq (cFinSum (fun t : Fin T =>
          cMul (Zout' ⟨t.val + 1, by omega⟩ c) (cConj (Zout' ⟨t.val, by omega⟩ c)))) =
        cNormSq (cFinSum (fun t : Fin T =>
          cMul (Zout ⟨t.val + 1, by omega⟩ c) (cConj (Zout ⟨t.val, by omega⟩ c))))) := by
  intro Q' K' V' H H' Ubar Ubar' O O' Zout'
  -- (1) H' t t' = uw^(t' - t) * H t t'
  have hH : ∀ t t', H' t t' = cMul (cPowInt uw ((t'.val : Int) - (t.val : Int))) (H t t') := by
    intro t t'
    show cHermDot (fun i => cMul (cMul u0 (cPowInt uw (t.val : Int))) (Q t i))
                  (fun i => cMul (cMul u0 (cPowInt uw (t'.val : Int))) (K t' i)) =
      cMul (cPowInt uw ((t'.val : Int) - (t.val : Int))) (cHermDot (Q t) (K t'))
    rw [cHermDot_phase_scale]
    have hph : cMul (cConj (cMul u0 (cPowInt uw (t.val : Int))))
                    (cMul u0 (cPowInt uw (t'.val : Int))) =
        cPowInt uw ((t'.val : Int) - (t.val : Int)) := by
      rw [cConj_mul, cMul_four_swap, cUnit_conj_mul hu0, cOne_mul, cMul_comm, ← cPowInt_sub huw]
    rw [hph]
  -- (2) Modulus invariance
  have hHnorm : ∀ t t', cNormSq (H' t t') = cNormSq (H t t') := by
    intro t t'
    rw [hH t t', cNormSq_unit_mul (cPowInt_unit huw _)]
  -- (3) Attention output equivariance
  have hO : ∀ t i, O' t i = fiberAct u0 uw (t.val : Int) (O t i) := by
    intro t i
    show cFinSum (fun t' => cSmul (A t t') (cMul (Ubar' t t') (V' t' i))) =
      cMul (cMul u0 (cPowInt uw (t.val : Int)))
           (cFinSum (fun t' => cSmul (A t t') (cMul (Ubar t t') (V t' i))))
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro t'
    rw [cSmul_mul_right]
    congr 1
    -- Show Ubar' t t' * V' t' i = (u0 * uw^t) * (Ubar t t' * V t' i)
    show cMul (cSmul (invDenom t t') (cConj (H' t t')))
              (cMul (cMul u0 (cPowInt uw (t'.val : Int))) (V t' i)) =
      cMul (cMul u0 (cPowInt uw (t.val : Int)))
           (cMul (cSmul (invDenom t t') (cConj (H t t'))) (V t' i))
    rw [hH t t', cConj_mul, cSmul_mul_left, cSmul_mul_left, cSmul_mul_right]
    congr 1
    have hph : cMul (cConj (cPowInt uw ((t'.val : Int) - (t.val : Int))))
                    (cMul u0 (cPowInt uw (t'.val : Int))) =
        cMul u0 (cPowInt uw (t.val : Int)) := by
      rw [← cPowInt_neg, ← cMul_assoc, cMul_comm _ u0, cMul_assoc, ← cPowInt_add huw]
      have hidx : -((t'.val : Int) - (t.val : Int)) + (t'.val : Int) = (t.val : Int) := by omega
      rw [hidx]
    calc cMul (cMul (cConj (cPowInt uw ((t'.val : Int) - (t.val : Int)))) (cConj (H t t')))
              (cMul (cMul u0 (cPowInt uw (t'.val : Int))) (V t' i))
        = cMul (cMul (cConj (cPowInt uw ((t'.val : Int) - (t.val : Int))))
                     (cMul u0 (cPowInt uw (t'.val : Int))))
               (cMul (cConj (H t t')) (V t' i)) := by
          apply cExt <;> simp [cMul] <;> grind
      _ = cMul (cMul u0 (cPowInt uw (t.val : Int))) (cMul (cConj (H t t')) (V t' i)) := by
          rw [hph]
  -- (4a) Token modulus invariance
  have hZnorm : ∀ t c, cNormSq (Zout' t c) = cNormSq (Zout t c) := by
    intro t c
    show cNormSq (fiberAct u0 uw (t.val : Int) (Zout t c)) = cNormSq (Zout t c)
    unfold fiberAct
    rw [cNormSq_unit_mul (cIsUnit_mul hu0 (cPowInt_unit huw _))]
  -- (4b) Channel lag-1 pooled modulus invariance
  have hLag1Pool : ∀ c : Fin C,
      cNormSq (cFinSum (fun t : Fin T =>
        cMul (Zout' ⟨t.val + 1, by omega⟩ c) (cConj (Zout' ⟨t.val, by omega⟩ c)))) =
      cNormSq (cFinSum (fun t : Fin T =>
        cMul (Zout ⟨t.val + 1, by omega⟩ c) (cConj (Zout ⟨t.val, by omega⟩ c)))) := by
    intro c
    have hsum : cFinSum (fun t : Fin T =>
          cMul (Zout' ⟨t.val + 1, by omega⟩ c) (cConj (Zout' ⟨t.val, by omega⟩ c))) =
        cMul uw (cFinSum (fun t : Fin T =>
          cMul (Zout ⟨t.val + 1, by omega⟩ c) (cConj (Zout ⟨t.val, by omega⟩ c)))) := by
      rw [← cFinSum_mul_left]
      apply cFinSum_congr
      intro t
      show cMul (fiberAct u0 uw (((t.val + 1 : Nat) : Int)) (Zout ⟨t.val + 1, by omega⟩ c))
                (cConj (fiberAct u0 uw (t.val : Int) (Zout ⟨t.val, by omega⟩ c))) =
        cMul uw (cMul (Zout ⟨t.val + 1, by omega⟩ c) (cConj (Zout ⟨t.val, by omega⟩ c)))
      rw [fiberAct_mul_conj hu0 huw]
      have h1 : (((t.val + 1 : Nat) : Int) - (t.val : Int)) = 1 := by omega
      rw [h1, cPowInt_one]
    rw [hsum, cNormSq_unit_mul huw]
  exact ⟨hH, hHnorm, hO, hZnorm, hLag1Pool⟩

/-- **Theorem 8E (Paper 8, Proposition 3 Finite-Precision AGC Boundary)**:
    In contrast to `(u0, uw)` phase equivariance (which Theorems 8B–8D prove holds
    identically for ALL `ε ≥ 0`), any strictly positive `ε > 0` in entry RMS
    normalization breaks exact `γ`-invariance for every non-unit gain `γ ≠ 1` on
    every nonzero sample `r ≠ 0`:
    `(|γ r|² / (γ² P + ε)) ≠ |r|² / (P + ε)`.
    In fact, the normalized energy ratio strictly increases with `γ > 1` and
    strictly collapses toward `0` as `γ → 0⁺` (`γ² P ≪ ε`). -/
theorem thm8e_eps_agc_boundary_obstruction
    (γ P ε : F) (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hP : 0 ≤ P) (hε : 0 < ε)
    (r : ComplexF F) (hr : r ≠ cZero) :
    cNormSq (cSmul γ r) / ((γ * γ) * P + ε) ≠ cNormSq r / (P + ε) := by
  have hnr : 0 < cNormSq r := cNormSq_pos_of_ne_zero hr
  have hγ2_pos : 0 < γ * γ := OF.mul_pos hγ hγ
  have hγ2_ne1 : γ * γ ≠ 1 := by
    intro h
    by_cases hgt : 1 < γ
    · have h1 : 0 < (γ - 1) * (γ + 1) := OF.mul_pos (by grind) (by grind)
      grind
    · have h1 : 0 < (1 - γ) * (1 + γ) := OF.mul_pos (by grind) (by grind)
      grind
  have hd1 : 0 < (γ * γ) * P + ε := by
    have := OF.mul_nonneg (by grind : 0 ≤ γ * γ) hP
    grind
  have hd2 : 0 < P + ε := by grind
  rw [cNormSq_smul]
  intro heq
  have hcross : (γ * γ * cNormSq r) * (P + ε) = cNormSq r * (γ * γ * P + ε) := by
    have hne1 : γ * γ * P + ε ≠ 0 := by grind
    have hne2 : P + ε ≠ 0 := by grind
    grind
  have hdiff : cNormSq r * ε * (γ * γ - 1) = 0 := by grind
  have hre : 0 < cNormSq r * ε := OF.mul_pos hnr hε
  by_cases hgt : 1 < γ * γ
  · have hpos := OF.mul_pos hre (by grind : 0 < γ * γ - 1)
    grind
  · have hpos := OF.mul_pos hre (by grind : 0 < 1 - γ * γ)
    grind

end Paper8
end FormalProofs
