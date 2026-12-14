/-
  FormalProofs/Paper9_RFFI_GaugeQuotient.lean
  Zero-axiom, zero-sorry Lean 4 formal proofs for Paper 9:
  "Intrinsic-Frame G-Equivariant Radio Frequency Fingerprint Identification"
  (RFFI_GaugeCausal_2026/paper/main.tex, Propositions 1-4, Eqs. 4-7).

  Key formal theorems proved over any linearly ordered field `[OrderedField F]`:
  1. `thm9a_weyl_intrinsic_frame_reduction` (Prop. 1, Eq. 5):
     Exact `(R_+, T_CFO) -> U(1)` reduction: Continuous-Phase Weyl Intrinsic-Frame
     Transport `z0[n] = z~[n] * conj(U)^n` maps `r'[n] = γ * u0 * uw^n * r[n]`
     identically to `z0'[n] = u0 * z0[n]` for arbitrary fractional CFO `uw ∈ U(1)`
     and gain `γ > 0` (in the `ε = 0` limit with non-vanishing lag-1 link `C1 ≠ 0`).
  2. `thm9b_fourth_order_kurtosis_and_pcov_invariance` (Prop. 2, Eq. 6):
     Exact invariance of spectral kurtosis `κ(f)` and normalized cross-subband
     power covariance `C_P(Δf, f)` under `R_+`, `U(1)`, arbitrary frame-wise
     phase noise `u_t ∈ U(1)`, and arbitrary static nonzero `H_eff(f) ≠ 0`, plus
     exact circular frequency-shift equivariance along `f`.
  3. `thm9c_conjugate_mirror_giq_invariance_and_vanishing` (Prop. 3, Eq. 7):
     (a) Exact cancellation of `γ`, `u0`, `|H(f1)|, |H(f2)|`, AND phases
         `∠H(f1), ∠H(f2)` in `G_IQ(δ, c)`;
     (b) Exact geometric-connection cancellation of the STFT integer-bin hop
         phase ramp `e^{j 2 ω_0 t H}` under `c' = c + k`;
     (c) Exact vanishing `G_IQ = 0` for zero-mean circularly symmetric payload
         symbols (`E_t[S_t(f1) S_t(f2) w_t] = 0`).
  4. `thm9d_berry_plaquette_and_volterra_equivariance` (Prop. 4):
     (a) Exact 2D Berry plaquette `P_t(f1, f2) = D_t(f1) * conj(D_t(f2))`
         invariance under `R_+`, `U(1)`, arbitrary static nonzero `H_eff(f)`,
         AND arbitrary common time-varying phase drift `ψ_t ∈ U(1)` (phase noise
         / residual CFO);
     (b) Exact charge-`+1` and charge-`+2` `U(1)` equivariance of odd/even
         Volterra fibers `|z0|^{2k} z0` and `|z0|^{2k} z0^2`, preserved by
         bias-free `ComplexConv1d` and polar `ModGELU`.
-/

import FormalProofs.ComplexAlg
import FormalProofs.Paper8_AMR_HeisenbergWeyl

namespace FormalProofs
namespace Paper9

open ComplexAlg
open Paper8

variable {F : Type} [OrderedField F]

/-- Real natural power `x^k` over `[OrderedField F]`. -/
def realPow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * realPow x k

/-- **Theorem 9A (Paper 9, Proposition 1, Eq. 5 — Continuous-Phase Weyl Intrinsic-Frame Transport)**:
    Given a complex burst `r : Int → ComplexF F` with RMS scale `sP > 0` (`ε = 0` limit),
    lag-1 autocorrelation `C1 = ∑_{n=0}^{L-1} z~[n+1] * conj(z~[n])`, and `sC > 0`
    satisfying `sC * sC = cNormSq C1` (non-vanishing lag-1 correlation `C1 ≠ 0`),
    define the unit Weyl link `U = (1/sC) • C1` and intrinsic-frame signal
    `z0[n] = z~[n] * conj(U)^n`.
    Under ANY `(γ, u0, uw) ∈ R_+ × U(1) × T_CFO` acting via `r'[n] = γ * u0 * uw^n * r[n]`:
    1. `U` and `U'` are exact unit phasors (`cIsUnit U ∧ cIsUnit U'`), with `U' = uw * U`.
    2. `z0'[n] = u0 * z0[n]` identically for every `n : Int` — exact `(R_+, T_CFO) → U(1)`
       reduction for arbitrary fractional CFO `uw ∈ U(1)`. -/
theorem thm9a_weyl_intrinsic_frame_reduction
    {L : Nat} (γ : F) (hγ : 0 < γ)
    (u0 uw : ComplexF F) (hu0 : cIsUnit u0) (huw : cIsUnit uw)
    (r : Int → ComplexF F)
    (sP sC : F) (hsP : 0 < sP) (hsC : 0 < sC)
    (hC1_norm :
      let z := fun n : Int => cSmul (1 / sP) (r n)
      let C1 := cFinSum (fun n : Fin L => cMul (z ((n.val : Int) + 1)) (cConj (z (n.val : Int))))
      sC * sC = cNormSq C1) :
    let r' := grfAction γ u0 uw r
    let z := fun n : Int => cSmul (1 / sP) (r n)
    let z' := fun n : Int => cSmul (1 / (γ * sP)) (r' n)
    let C1 := cFinSum (fun n : Fin L => cMul (z ((n.val : Int) + 1)) (cConj (z (n.val : Int))))
    let C1' := cFinSum (fun n : Fin L => cMul (z' ((n.val : Int) + 1)) (cConj (z' (n.val : Int))))
    let U := cSmul (1 / sC) C1
    let U' := cSmul (1 / sC) C1'
    let z0 := fun n : Int => cMul (z n) (cPowInt (cConj U) n)
    let z0' := fun n : Int => cMul (z' n) (cPowInt (cConj U') n)
    cIsUnit U ∧ cIsUnit U' ∧ U' = cMul uw U ∧ (∀ n : Int, z0' n = cMul u0 (z0 n)) := by
  intro r' z z' C1 C1' U U' z0 z0'
  -- Step 1: z' n = fiberAct u0 uw n (z n)
  have hz' : ∀ n : Int, z' n = fiberAct u0 uw n (z n) := by
    intro n
    show cSmul (1 / (γ * sP)) (cSmul γ (cMul (cMul u0 (cPowInt uw n)) (r n))) =
      cMul (cMul u0 (cPowInt uw n)) (cSmul (1 / sP) (r n))
    rw [cSmul_smul, cSmul_mul_right]
    have hγ0 : γ ≠ 0 := by grind
    have hs0 : sP ≠ 0 := by grind
    have hcoeff : (1 / (γ * sP)) * γ = 1 / sP := by grind
    rw [hcoeff]
  -- Step 2: C1' = uw * C1
  have hC1' : C1' = cMul uw C1 := by
    show cFinSum (fun n : Fin L => cMul (z' ((n.val : Int) + 1)) (cConj (z' (n.val : Int)))) =
      cMul uw (cFinSum (fun n : Fin L => cMul (z ((n.val : Int) + 1)) (cConj (z (n.val : Int)))))
    rw [← cFinSum_mul_left]
    apply cFinSum_congr
    intro n
    rw [hz', hz', fiberAct_mul_conj hu0 huw]
    have h1 : ((n.val : Int) + 1) - (n.val : Int) = 1 := by omega
    rw [h1, cPowInt_one]
  -- Step 3: cIsUnit U, U' = uw * U, cIsUnit U'
  have hU_unit : cIsUnit U := by
    show cNormSq (cSmul (1 / sC) C1) = 1
    rw [cNormSq_smul]
    have hsC0 : sC ≠ 0 := by grind
    have hnorm : cNormSq C1 = sC * sC := hC1_norm.symm
    rw [hnorm]
    grind
  have hU' : U' = cMul uw U := by
    show cSmul (1 / sC) C1' = cMul uw (cSmul (1 / sC) C1)
    rw [hC1', cSmul_mul_right]
  have hU'_unit : cIsUnit U' := by
    rw [hU']; exact cIsUnit_mul huw hU_unit
  -- Step 4: z0' n = u0 * z0 n
  have hz0' : ∀ n : Int, z0' n = cMul u0 (z0 n) := by
    intro n
    show cMul (z' n) (cPowInt (cConj U') n) = cMul u0 (cMul (z n) (cPowInt (cConj U) n))
    rw [hz' n, hU', cConj_mul, cPowInt_cMul, ← cPowInt_conj, ← cPowInt_neg]
    unfold fiberAct
    have hcancel : cMul (cPowInt uw n) (cPowInt uw (-n)) = cOne := by
      rw [← cPowInt_add huw]
      have hz0 : n + (-n) = 0 := by omega
      rw [hz0, cPowInt_zero]
    calc cMul (cMul (cMul u0 (cPowInt uw n)) (z n))
              (cMul (cPowInt uw (-n)) (cPowInt (cConj U) n))
        = cMul (cMul (cPowInt uw n) (cPowInt uw (-n)))
               (cMul u0 (cMul (z n) (cPowInt (cConj U) n))) := by
          apply cExt <;> simp [cMul] <;> grind
      _ = cMul u0 (cMul (z n) (cPowInt (cConj U) n)) := by rw [hcancel, cOne_mul]
  exact ⟨hU_unit, hU'_unit, hU', hz0'⟩

/-- Mean subband power `m2(S, f) = (1/T) ∑_t |S_t(f)|²`. -/
def subbandM2 {T K : Nat} (S : Fin T → Fin K → ComplexF F) (f : Fin K) : F :=
  OF.finSum (fun t : Fin T => cNormSq (S t f)) / (T : F)

/-- Spectral kurtosis ratio `κ(S, f) = E_t[P_t(f)²] / m2(f)²` (Eq. 6a). -/
def spectralKurtosis {T K : Nat} (S : Fin T → Fin K → ComplexF F) (f : Fin K) : F :=
  let m2 := subbandM2 S f
  (OF.finSum (fun t : Fin T => cNormSq (S t f) * cNormSq (S t f)) / (T : F)) / (m2 * m2)

/-- Normalized subband power fluctuation `P~_t(f) = P_t(f) / m2(f) - 1`. -/
def normPowerFluct {T K : Nat} (S : Fin T → Fin K → ComplexF F) (t : Fin T) (f : Fin K) : F :=
  cNormSq (S t f) / subbandM2 S f - 1

/-- Normalized cross-subband power covariance `C_P(f1, f2) = E_t[P~_t(f1) * P~_t(f2)]` (Eq. 6b). -/
def powerCov {T K : Nat} (S : Fin T → Fin K → ComplexF F) (f1 f2 : Fin K) : F :=
  OF.finSum (fun t : Fin T => normPowerFluct S t f1 * normPowerFluct S t f2) / (T : F)

/-- **Theorem 9B (Paper 9, Proposition 2, Eq. 6 — H_LTI-Invariant 4th-Order Moments)**:
    Under the quasi-static narrowband STFT action `S'_t(f) = γ * u0 * u_t * H(f) * S_t(f)`
    with `γ > 0`, `|u0| = 1`, arbitrary frame-dependent phase `|u_t| = 1`, and arbitrary
    static nonzero channel response `H(f) ≠ 0` (`T ≥ 1`):
    1. For every subband `f` with `m2(f) > 0`, `κ(S', f) = κ(S, f)` identically.
    2. For every subband `f` with `m2(f) > 0`, `P~'_t(f) = P~_t(f)` pointwise, so
       for any pair `(f1, f2)` with `m2(f1) > 0, m2(f2) > 0`,
       `C_P(S', f1, f2) = C_P(S, f1, f2)` identically.
    3. Under any circular frequency-index shift `shift : Fin K → Fin K`,
       `κ(S ∘ shift, f) = κ(S, shift f)` and
       `C_P(S ∘ shift, f, step f) = C_P(S, shift f, shift (step f))` (so whenever
       `shift ((f + Δf) mod K) = (shift f + Δf) mod K`, `C_P` is strictly circularly
       equivariant along `f`). -/
theorem thm9b_fourth_order_kurtosis_and_pcov_invariance
    {T K : Nat} (hT : 0 < (T : F))
    (γ : F) (hγ : 0 < γ)
    (u0 : ComplexF F) (hu0 : cIsUnit u0)
    (ut : Fin T → ComplexF F) (hut : ∀ t, cIsUnit (ut t))
    (H : Fin K → ComplexF F) (hH : ∀ f, H f ≠ cZero)
    (S : Fin T → Fin K → ComplexF F) :
    let S' := fun (t : Fin T) (f : Fin K) =>
      cSmul γ (cMul (cMul u0 (ut t)) (cMul (H f) (S t f)))
    -- (1) Spectral kurtosis invariance
    (∀ f : Fin K, 0 < subbandM2 S f → spectralKurtosis S' f = spectralKurtosis S f)
    -- (2) Normalized power fluctuation & cross-subband power covariance invariance
    ∧ (∀ (f1 f2 : Fin K), 0 < subbandM2 S f1 → 0 < subbandM2 S f2 →
        powerCov S' f1 f2 = powerCov S f1 f2)
    -- (3) Circular frequency-shift equivariance
    ∧ (∀ (shift step : Fin K → Fin K) (f : Fin K),
        let Ssh := fun (t : Fin T) (f0 : Fin K) => S t (shift f0)
        spectralKurtosis Ssh f = spectralKurtosis S (shift f)
        ∧ powerCov Ssh f (step f) = powerCov S (shift f) (shift (step f))) := by
  intro S'
  -- Pointwise power scaling P'_t(f) = c(f) * P_t(f) where c(f) = γ² * |H(f)|² > 0
  have hP : ∀ (t : Fin T) (f : Fin K),
      cNormSq (S' t f) = ((γ * γ) * cNormSq (H f)) * cNormSq (S t f) := by
    intro t f
    show cNormSq (cSmul γ (cMul (cMul u0 (ut t)) (cMul (H f) (S t f)))) =
      ((γ * γ) * cNormSq (H f)) * cNormSq (S t f)
    rw [cNormSq_smul, cNormSq_unit_mul (cIsUnit_mul hu0 (hut t)), cNormSq_mul]
    grind
  have hc_pos : ∀ f : Fin K, 0 < (γ * γ) * cNormSq (H f) := by
    intro f
    exact OF.mul_pos (OF.mul_pos hγ hγ) (cNormSq_pos_of_ne_zero (hH f))
  have hm2 : ∀ f : Fin K, subbandM2 S' f = ((γ * γ) * cNormSq (H f)) * subbandM2 S f := by
    intro f
    unfold subbandM2
    have hsum : OF.finSum (fun t : Fin T => cNormSq (S' t f)) =
        ((γ * γ) * cNormSq (H f)) * OF.finSum (fun t : Fin T => cNormSq (S t f)) := by
      rw [← OF.finSum_mul_left]
      exact OF.finSum_eq_of_eq (fun t => hP t f)
    rw [hsum]
    have hT0 : (T : F) ≠ 0 := by grind
    grind
  -- (1) Kurtosis invariance
  have hKurt : ∀ f : Fin K, 0 < subbandM2 S f → spectralKurtosis S' f = spectralKurtosis S f := by
    intro f hm2_pos
    unfold spectralKurtosis
    dsimp only
    let cf := (γ * γ) * cNormSq (H f)
    have hcf_pos : 0 < cf := hc_pos f
    have hsum4 : OF.finSum (fun t : Fin T => cNormSq (S' t f) * cNormSq (S' t f)) =
        (cf * cf) * OF.finSum (fun t : Fin T => cNormSq (S t f) * cNormSq (S t f)) := by
      rw [← OF.finSum_mul_left]
      apply OF.finSum_eq_of_eq
      intro t
      rw [hP t f]
      grind
    rw [hsum4, hm2 f]
    have hscale : ∀ (c num m tVal : F), 0 < c → 0 < m → 0 < tVal →
        ((c * c) * num / tVal) / ((c * m) * (c * m)) = (num / tVal) / (m * m) := by
      intro c num m tVal hc hm ht
      have hc0 : c ≠ 0 := by grind
      have hm0 : m ≠ 0 := by grind
      have ht0 : tVal ≠ 0 := by grind
      grind
    exact hscale cf _ (subbandM2 S f) (T : F) hcf_pos hm2_pos hT
  -- (2) Pointwise P~ invariance and C_P invariance
  have hFluct : ∀ (t : Fin T) (f : Fin K), 0 < subbandM2 S f →
      normPowerFluct S' t f = normPowerFluct S t f := by
    intro t f hm2_pos
    unfold normPowerFluct
    rw [hP t f, hm2 f]
    have hscale : ∀ (c p m : F), 0 < c → 0 < m → (c * p) / (c * m) - 1 = p / m - 1 := by
      intro c p m hc hm
      have hc0 : c ≠ 0 := by grind
      have hm0 : m ≠ 0 := by grind
      grind
    exact hscale ((γ * γ) * cNormSq (H f)) (cNormSq (S t f)) (subbandM2 S f) (hc_pos f) hm2_pos
  have hCov : ∀ (f1 f2 : Fin K), 0 < subbandM2 S f1 → 0 < subbandM2 S f2 →
      powerCov S' f1 f2 = powerCov S f1 f2 := by
    intro f1 f2 hm1 hm2'
    unfold powerCov
    congr 1
    apply OF.finSum_eq_of_eq
    intro t
    rw [hFluct t f1 hm1, hFluct t f2 hm2']
  -- (3) Circular shift equivariance (definitional!)
  have hShift : ∀ (shift step : Fin K → Fin K) (f : Fin K),
      let Ssh := fun (t : Fin T) (f0 : Fin K) => S t (shift f0)
      spectralKurtosis Ssh f = spectralKurtosis S (shift f)
      ∧ powerCov Ssh f (step f) = powerCov S (shift f) (shift (step f)) := by
    intro shift step f
    exact ⟨rfl, rfl⟩
  exact ⟨hKurt, hCov, hShift⟩

/-- Squared normalized conjugate-mirror coherence `G_IQ²` (Eq. 7 in the `ε = 0` limit):
    `G2(S, f1, f2, w) = |E_t[S_t(f1) S_t(f2) w_t]|² / (m2(f1) m2(f2))`. -/
def mirrorCoherenceSq {T K : Nat} (S : Fin T → Fin K → ComplexF F)
    (f1 f2 : Fin K) (w : Fin T → ComplexF F) : F :=
  let num := cSmul (1 / (T : F)) (cFinSum (fun t : Fin T => cMul (cMul (S t f1) (S t f2)) (w t)))
  cNormSq num / (subbandM2 S f1 * subbandM2 S f2)

/-- **Theorem 9C (Paper 9, Proposition 3, Eq. 7 — Center-Indexed Conjugate-Mirror Coherence)**:
    1. **Static-Channel & `R_+ × U(1)` Exact Invariance**:
       Under `S'_t(f) = γ * u0 * H(f) * S_t(f)` (`γ > 0`, `|u0| = 1`, static
       `H(f1) ≠ 0, H(f2) ≠ 0`, `m2(f1) > 0, m2(f2) > 0`), BOTH magnitude AND phase
       of `H(f1)`, `H(f2)`, `γ`, and `u0` cancel identically:
       `G2(S', f1, f2, w) = G2(S, f1, f2, w)` for ANY twist phasor sequence `w_t`.
    2. **Geometric-Connection Integer-Bin Shift Cancellation**:
       Let `w0 ∈ U(1)` be the per-bin STFT hop phasor `e^{j 2π H / K}`. Under an
       integer-bin shift `k ∈ ℤ`, `S_sh t f = w0^(k * t) * S t (f - k)`. Evaluating
       the geometric connection `conj(w0)^(2 * c' * t)` at shifted center `c' = c + k`
       cancels the STFT hop phase ramp `w0^(2 * k * t)` IDENTICALLY:
       `S_sh(f1') * S_sh(f2') * conj(w0)^(2*(c+k)*t) = S(f1) * S(f2) * conj(w0)^(2*c*t)`.
    3. **Circular Symmetry Vanishing (`ν_k = 0`)**:
       Whenever the conjugate-mirror moment vanishes (`∑_t S_t(f1) S_t(f2) w_t = 0`),
       `G2(S, f1, f2, w) = 0` identically (and remains `0` under any static channel). -/
theorem thm9c_conjugate_mirror_giq_invariance_and_vanishing
    {T K : Nat} (hT : 0 < (T : F))
    (γ : F) (hγ : 0 < γ)
    (u0 : ComplexF F) (hu0 : cIsUnit u0)
    (H : Fin K → ComplexF F)
    (S : Fin T → Fin K → ComplexF F)
    (f1 f2 : Fin K) (hH1 : H f1 ≠ cZero) (hH2 : H f2 ≠ cZero)
    (hm1 : 0 < subbandM2 S f1) (hm2 : 0 < subbandM2 S f2)
    (w : Fin T → ComplexF F) :
    let S' := fun (t : Fin T) (f : Fin K) => cSmul γ (cMul u0 (cMul (H f) (S t f)))
    -- (1) Exact static-channel, R_+, U(1) invariance
    mirrorCoherenceSq S' f1 f2 w = mirrorCoherenceSq S f1 f2 w
    -- (2) Exact geometric-connection integer-bin shift cancellation
    ∧ (∀ (w0 : ComplexF F) (_hw0 : cIsUnit w0) (c k t : Int) (s1 s2 : ComplexF F),
        cMul (cMul (cMul (cPowInt w0 (k * t)) s1) (cMul (cPowInt w0 (k * t)) s2))
             (cPowInt (cConj w0) (2 * (c + k) * t)) =
        cMul (cMul s1 s2) (cPowInt (cConj w0) (2 * c * t)))
    -- (3) Exact vanishing under circularly symmetric payload symbols
    ∧ (cFinSum (fun t : Fin T => cMul (cMul (S t f1) (S t f2)) (w t)) = cZero →
        mirrorCoherenceSq S f1 f2 w = 0 ∧ mirrorCoherenceSq S' f1 f2 w = 0) := by
  intro S'
  -- Part (1): Exact invariance of mirrorCoherenceSq
  have hInv : mirrorCoherenceSq S' f1 f2 w = mirrorCoherenceSq S f1 f2 w := by
    unfold mirrorCoherenceSq
    dsimp only
    let α := cSmul (γ * γ) (cMul (cMul u0 u0) (cMul (H f1) (H f2)))
    have hsum : cFinSum (fun t : Fin T => cMul (cMul (S' t f1) (S' t f2)) (w t)) =
        cMul α (cFinSum (fun t : Fin T => cMul (cMul (S t f1) (S t f2)) (w t))) := by
      rw [← cFinSum_mul_left]
      apply cFinSum_congr
      intro t
      show cMul (cMul (cSmul γ (cMul u0 (cMul (H f1) (S t f1))))
                      (cSmul γ (cMul u0 (cMul (H f2) (S t f2))))) (w t) =
        cMul (cSmul (γ * γ) (cMul (cMul u0 u0) (cMul (H f1) (H f2))))
             (cMul (cMul (S t f1) (S t f2)) (w t))
      apply cExt <;> simp [cMul, cSmul] <;> grind
    have hα_norm : cNormSq α = ((γ * γ) * cNormSq (H f1)) * ((γ * γ) * cNormSq (H f2)) := by
      show cNormSq (cSmul (γ * γ) (cMul (cMul u0 u0) (cMul (H f1) (H f2)))) = _
      rw [cNormSq_smul, cNormSq_unit_mul (cIsUnit_mul hu0 hu0), cNormSq_mul]
      grind
    have hnum_norm : cNormSq (cSmul (1 / (T : F)) (cFinSum (fun t : Fin T => cMul (cMul (S' t f1) (S' t f2)) (w t)))) =
        (((γ * γ) * cNormSq (H f1)) * ((γ * γ) * cNormSq (H f2))) *
        cNormSq (cSmul (1 / (T : F)) (cFinSum (fun t : Fin T => cMul (cMul (S t f1) (S t f2)) (w t)))) := by
      rw [hsum, cNormSq_smul, cNormSq_mul, hα_norm, cNormSq_smul]
      grind
    have hm_scale : ∀ f : Fin K, subbandM2 S' f = ((γ * γ) * cNormSq (H f)) * subbandM2 S f := by
      intro f
      unfold subbandM2
      have hs : OF.finSum (fun t : Fin T => cNormSq (S' t f)) =
          ((γ * γ) * cNormSq (H f)) * OF.finSum (fun t : Fin T => cNormSq (S t f)) := by
        rw [← OF.finSum_mul_left]
        apply OF.finSum_eq_of_eq
        intro t
        show cNormSq (cSmul γ (cMul u0 (cMul (H f) (S t f)))) =
          ((γ * γ) * cNormSq (H f)) * cNormSq (S t f)
        rw [cNormSq_smul, cNormSq_unit_mul hu0, cNormSq_mul]
        grind
      rw [hs]
      have hT0 : (T : F) ≠ 0 := by grind
      grind
    rw [hnum_norm, hm_scale f1, hm_scale f2]
    have hc1 : 0 < (γ * γ) * cNormSq (H f1) := OF.mul_pos (OF.mul_pos hγ hγ) (cNormSq_pos_of_ne_zero hH1)
    have hc2 : 0 < (γ * γ) * cNormSq (H f2) := OF.mul_pos (OF.mul_pos hγ hγ) (cNormSq_pos_of_ne_zero hH2)
    have hscale : ∀ (c1 c2 m1 m2 N2 : F), 0 < c1 → 0 < c2 → 0 < m1 → 0 < m2 →
        ((c1 * c2) * N2) / ((c1 * m1) * (c2 * m2)) = N2 / (m1 * m2) := by
      intro c1 c2 m1 m2 N2 h1 h2 h3 h4
      have : c1 ≠ 0 := by grind
      have : c2 ≠ 0 := by grind
      have : m1 ≠ 0 := by grind
      have : m2 ≠ 0 := by grind
      grind
    exact hscale _ _ (subbandM2 S f1) (subbandM2 S f2) _ hc1 hc2 hm1 hm2
  -- Part (2): Geometric connection cancellation of STFT integer-bin hop phase
  have hGeo : ∀ (w0 : ComplexF F) (hw0 : cIsUnit w0) (c k t : Int) (s1 s2 : ComplexF F),
      cMul (cMul (cMul (cPowInt w0 (k * t)) s1) (cMul (cPowInt w0 (k * t)) s2))
           (cPowInt (cConj w0) (2 * (c + k) * t)) =
      cMul (cMul s1 s2) (cPowInt (cConj w0) (2 * c * t)) := by
    intro w0 hw0 c k t s1 s2
    have hph : cMul (cMul (cPowInt w0 (k * t)) (cPowInt w0 (k * t)))
                    (cPowInt (cConj w0) (2 * (c + k) * t)) =
        cPowInt (cConj w0) (2 * c * t) := by
      rw [← cPowInt_add hw0, ← cPowInt_conj, ← cPowInt_neg, ← cPowInt_add hw0]
      have hexp : k * t + k * t + -(2 * (c + k) * t) = -(2 * c * t) := by grind
      rw [hexp, cPowInt_neg, cPowInt_conj]
    calc cMul (cMul (cMul (cPowInt w0 (k * t)) s1) (cMul (cPowInt w0 (k * t)) s2))
              (cPowInt (cConj w0) (2 * (c + k) * t))
        = cMul (cMul s1 s2)
               (cMul (cMul (cPowInt w0 (k * t)) (cPowInt w0 (k * t)))
                     (cPowInt (cConj w0) (2 * (c + k) * t))) := by
          apply cExt <;> simp [cMul] <;> grind
      _ = cMul (cMul s1 s2) (cPowInt (cConj w0) (2 * c * t)) := by rw [hph]
  -- Part (3): Circular symmetry vanishing
  have hVanish : cFinSum (fun t : Fin T => cMul (cMul (S t f1) (S t f2)) (w t)) = cZero →
      mirrorCoherenceSq S f1 f2 w = 0 ∧ mirrorCoherenceSq S' f1 f2 w = 0 := by
    intro h0
    have hS0 : mirrorCoherenceSq S f1 f2 w = 0 := by
      unfold mirrorCoherenceSq
      dsimp only
      rw [h0, cSmul_cZero, cNormSq_zero]
      grind
    exact ⟨hS0, by rw [hInv, hS0]⟩
  exact ⟨hInv, hGeo, hVanish⟩

/-- **Theorem 9D (Paper 9, Proposition 4 — 2D Berry Plaquette & Charge-(+1,+2) U(1)-Volterra Fibers)**:
    1. **2D Berry Plaquette Full Invariance** (stronger than static `H_eff` alone!):
       Under `S'_t(f) = γ * u0 * ψ_t * H(f) * S_t(f)` where `γ > 0`, `|u0| = 1`,
       `H(f1) ≠ 0, H(f2) ≠ 0`, AND `ψ_t ∈ U(1)` is ANY common time-varying frame
       phase drift (oscillator phase noise / residual CFO):
       - The normalized inter-frame link `D_t(f) = (1/s_f) • (S_{t+1}(f) conj(S_t(f)))`
         cancels `γ`, `u0`, and static `H(f)` identically, leaving ONLY the common
         inter-frame phase jump `ψ_{t+1} conj(ψ_t)`:
         `D'_t(f) = (ψ_{t+1} conj(ψ_t)) * D_t(f)`.
       - The 2D Berry plaquette `P_t(f1, f2) = D_t(f1) * conj(D_t(f2))` cancels that
         phase jump as well, attaining **exact invariance**: `P'_t(f1, f2) = P_t(f1, f2)`.
    2. **Coherent `U(1)`-Volterra Fibers Equivariance**:
       Under `z0'[n] = u0 * z0[n]` (`|u0| = 1`, guaranteed by Theorem 9A):
       - Odd-order Volterra fiber `|z0|^{2k} z0` transforms with exact **charge `+1`** (`u0`);
       - Anti-covariant even-order fiber `|z0|^{2k} z0²` transforms with exact **charge `+2`** (`u0²`);
       - For ANY integer/natural charge `q : Nat`, both bias-free `ComplexConv1d`
         and polar radial nonlinearities (`ModGELU`) preserve exact charge-`q`
         `U(1)` equivariance (`u0^q`). -/
theorem thm9d_berry_plaquette_and_volterra_equivariance
    {K_conv Cin Cout : Nat}
    (γ : F) (hγ : 0 < γ)
    (u0 ψ0 ψ1 : ComplexF F) (hu0 : cIsUnit u0) (hψ0 : cIsUnit ψ0) (hψ1 : cIsUnit ψ1)
    (H1 H2 : ComplexF F) (hH1 : H1 ≠ cZero) (hH2 : H2 ≠ cZero)
    (s01 s11 s02 s12 : ComplexF F)
    (n1 n2 : F) (hn1 : 0 < n1) (hn2 : 0 < n2) :
    let act := fun (ψ H s : ComplexF F) => cSmul γ (cMul u0 (cMul ψ (cMul H s)))
    let L1 := cMul s11 (cConj s01)
    let L2 := cMul s12 (cConj s02)
    let L1' := cMul (act ψ1 H1 s11) (cConj (act ψ0 H1 s01))
    let L2' := cMul (act ψ1 H2 s12) (cConj (act ψ0 H2 s02))
    let D1 := cSmul (1 / n1) L1
    let D2 := cSmul (1 / n2) L2
    let D1' := cSmul (1 / ((γ * γ) * cNormSq H1 * n1)) L1'
    let D2' := cSmul (1 / ((γ * γ) * cNormSq H2 * n2)) L2'
    let jump := cMul ψ1 (cConj ψ0)
    -- (1a) Inter-frame link cancels γ, u0, and static H(f), isolating only jump = ψ1 * conj(ψ0)
    D1' = cMul jump D1 ∧ D2' = cMul jump D2
    -- (1b) 2D Berry plaquette cancels γ, u0, H(f1), H(f2), AND time-varying phase drift ψ_t!
    ∧ cMul D1' (cConj D2') = cMul D1 (cConj D2)
    -- (1c) Unit-norm preservation when n1, n2 equal the link moduli |L1|, |L2|
    ∧ (n1 * n1 = cNormSq L1 → cIsUnit D1 ∧ cIsUnit D1')
    ∧ (n2 * n2 = cNormSq L2 → cIsUnit D2 ∧ cIsUnit D2')
    -- (2a) Odd Volterra fiber |z|^{2k} z has exact U(1) charge +1
    ∧ (∀ (k : Nat) (z : ComplexF F),
        cSmul (realPow (cNormSq (cMul u0 z)) k) (cMul u0 z) =
        cMul u0 (cSmul (realPow (cNormSq z) k) z))
    -- (2b) Even/anti-covariant Volterra fiber |z|^{2k} z² has exact U(1) charge +2
    ∧ (∀ (k : Nat) (z : ComplexF F),
        cSmul (realPow (cNormSq (cMul u0 z)) k) (cMul (cMul u0 z) (cMul u0 z)) =
        cMul (cMul u0 u0) (cSmul (realPow (cNormSq z) k) (cMul z z)))
    -- (2c) Charge-q preservation under bias-free ComplexConv1d & polar ModGELU
    ∧ (∀ (q : Nat) (Z : Int → Fin Cin → ComplexF F)
        (τ : Fin K_conv → Int) (W : Fin K_conv → Fin Cout → Fin Cin → ComplexF F)
        (φ : F → F) (t : Int) (o : Fin Cout) (c : Fin Cin),
        let Z' := fun (n : Int) (ch : Fin Cin) => cMul (cPowNat u0 q) (Z n ch)
        cFinSum (fun k => cFinSum (fun ch => cMul (W k o ch) (Z' (t + τ k) ch))) =
          cMul (cPowNat u0 q) (cFinSum (fun k => cFinSum (fun ch => cMul (W k o ch) (Z (t + τ k) ch))))
        ∧ cSmul (φ (cNormSq (Z' t c))) (Z' t c) =
          cMul (cPowNat u0 q) (cSmul (φ (cNormSq (Z t c))) (Z t c))) := by
  intro act L1 L2 L1' L2' D1 D2 D1' D2' jump
  -- Helper for single-subband link transformation
  have hLink : ∀ (H s0 s1 : ComplexF F) (n : F), H ≠ cZero → 0 < n →
      cSmul (1 / ((γ * γ) * cNormSq H * n))
            (cMul (act ψ1 H s1) (cConj (act ψ0 H s0))) =
      cMul jump (cSmul (1 / n) (cMul s1 (cConj s0))) := by
    intro H s0 s1 n hH hn
    have hL : cMul (act ψ1 H s1) (cConj (act ψ0 H s0)) =
        cSmul ((γ * γ) * cNormSq H) (cMul jump (cMul s1 (cConj s0))) := by
      show cMul (cSmul γ (cMul u0 (cMul ψ1 (cMul H s1))))
                (cConj (cSmul γ (cMul u0 (cMul ψ0 (cMul H s0))))) =
        cSmul ((γ * γ) * cNormSq H) (cMul (cMul ψ1 (cConj ψ0)) (cMul s1 (cConj s0)))
      have hu_re : u0.re * u0.re + u0.im * u0.im = 1 := hu0
      apply cExt <;> simp [cMul, cConj, cSmul, cNormSq] <;> grind
    rw [hL, cSmul_smul, cSmul_mul_right]
    have hγ2 : 0 < γ * γ := OF.mul_pos hγ hγ
    have hH2 : 0 < cNormSq H := cNormSq_pos_of_ne_zero hH
    have hc : 0 < (γ * γ) * cNormSq H := OF.mul_pos hγ2 hH2
    have hcoeff : (1 / ((γ * γ) * cNormSq H * n)) * ((γ * γ) * cNormSq H) = 1 / n := by
      have hc0 : (γ * γ) * cNormSq H ≠ 0 := by grind
      have hn0 : n ≠ 0 := by grind
      grind
    rw [hcoeff]
  have hD1 : D1' = cMul jump D1 := hLink H1 s01 s11 n1 hH1 hn1
  have hD2 : D2' = cMul jump D2 := hLink H2 s02 s12 n2 hH2 hn2
  -- (1b) Berry plaquette invariance
  have hBerry : cMul D1' (cConj D2') = cMul D1 (cConj D2) := by
    rw [hD1, hD2, cConj_mul, cMul_four_swap]
    have hju : cIsUnit jump := cIsUnit_mul hψ1 (cIsUnit_conj hψ0)
    rw [cUnit_mul_conj hju, cOne_mul]
  -- (1c) Unit-norm preservation of normalized links D1, D2
  have hUnitD1 : n1 * n1 = cNormSq L1 → cIsUnit D1 ∧ cIsUnit D1' := by
    intro hn1sq
    have hD1u : cIsUnit D1 := by
      show cNormSq (cSmul (1 / n1) L1) = 1
      rw [cNormSq_smul, ← hn1sq]
      have hn0 : n1 ≠ 0 := by grind
      grind
    exact ⟨hD1u, by rw [hD1]; exact cIsUnit_mul (cIsUnit_mul hψ1 (cIsUnit_conj hψ0)) hD1u⟩
  have hUnitD2 : n2 * n2 = cNormSq L2 → cIsUnit D2 ∧ cIsUnit D2' := by
    intro hn2sq
    have hD2u : cIsUnit D2 := by
      show cNormSq (cSmul (1 / n2) L2) = 1
      rw [cNormSq_smul, ← hn2sq]
      have hn0 : n2 ≠ 0 := by grind
      grind
    exact ⟨hD2u, by rw [hD2]; exact cIsUnit_mul (cIsUnit_mul hψ1 (cIsUnit_conj hψ0)) hD2u⟩
  -- (2a) Odd Volterra fiber charge +1
  have hV1 : ∀ (k : Nat) (z : ComplexF F),
      cSmul (realPow (cNormSq (cMul u0 z)) k) (cMul u0 z) =
      cMul u0 (cSmul (realPow (cNormSq z) k) z) := by
    intro k z
    rw [cNormSq_unit_mul hu0, cSmul_mul_right]
  -- (2b) Even Volterra fiber charge +2
  have hV2 : ∀ (k : Nat) (z : ComplexF F),
      cSmul (realPow (cNormSq (cMul u0 z)) k) (cMul (cMul u0 z) (cMul u0 z)) =
      cMul (cMul u0 u0) (cSmul (realPow (cNormSq z) k) (cMul z z)) := by
    intro k z
    rw [cNormSq_unit_mul hu0, cMul_four_swap, cSmul_mul_right]
  -- (2c) Charge-q preservation
  have hChargeQ : ∀ (q : Nat) (Z : Int → Fin Cin → ComplexF F)
      (τ : Fin K_conv → Int) (W : Fin K_conv → Fin Cout → Fin Cin → ComplexF F)
      (φ : F → F) (t : Int) (o : Fin Cout) (c : Fin Cin),
      let Z' := fun (n : Int) (ch : Fin Cin) => cMul (cPowNat u0 q) (Z n ch)
      cFinSum (fun k => cFinSum (fun ch => cMul (W k o ch) (Z' (t + τ k) ch))) =
        cMul (cPowNat u0 q) (cFinSum (fun k => cFinSum (fun ch => cMul (W k o ch) (Z (t + τ k) ch))))
      ∧ cSmul (φ (cNormSq (Z' t c))) (Z' t c) =
        cMul (cPowNat u0 q) (cSmul (φ (cNormSq (Z t c))) (Z t c)) := by
    intro q Z τ W φ t o c
    dsimp only
    constructor
    · rw [← cFinSum_mul_left]
      apply cFinSum_congr; intro k
      rw [← cFinSum_mul_left]
      apply cFinSum_congr; intro ch
      rw [← cMul_assoc, cMul_comm (W k o ch), cMul_assoc]
    · rw [cNormSq_unit_mul (cPowNat_unit hu0 q), cSmul_mul_right]
  exact ⟨hD1, hD2, hBerry, hUnitD1, hUnitD2, hV1, hV2, hChargeQ⟩

end Paper9
end FormalProofs
