/-
  FormalProofs/ComplexAlg.lean
  Zero-axiom, zero-sorry algebraic complex numbers `ComplexF F` over any linearly
  ordered field `[OrderedField F]`, supporting unit-circle `U(1)` gauge actions,
  integer powers `cPowInt`, finite complex sums `cFinSum`, and Hermitian inner
  products `cHermDot`.

  Used by Paper 8 (CommSignal_MechInterp_2026: discrete Heisenberg-Weyl gauge
  equivariance) and Paper 9 (RFFI_GaugeCausal_2026: quotient operators, Berry
  plaquettes, and charge-(+1,+2) U(1)-Volterra fibers).
-/

import FormalProofs.Common

namespace FormalProofs

/-- Algebraic complex numbers over any linearly ordered field `F`. -/
structure ComplexF (F : Type) where
  re : F
  im : F
deriving Repr, DecidableEq

namespace ComplexAlg

variable {F : Type} [OrderedField F]

def cZero : ComplexF F := ⟨0, 0⟩
def cOne : ComplexF F := ⟨1, 0⟩
def cAdd (a b : ComplexF F) : ComplexF F := ⟨a.re + b.re, a.im + b.im⟩
def cSub (a b : ComplexF F) : ComplexF F := ⟨a.re - b.re, a.im - b.im⟩
def cNeg (a : ComplexF F) : ComplexF F := ⟨-a.re, -a.im⟩
def cMul (a b : ComplexF F) : ComplexF F :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def cConj (a : ComplexF F) : ComplexF F := ⟨a.re, -a.im⟩
def cSmul (r : F) (a : ComplexF F) : ComplexF F := ⟨r * a.re, r * a.im⟩
def cNormSq (a : ComplexF F) : F := a.re * a.re + a.im * a.im
def cIsUnit (u : ComplexF F) : Prop := cNormSq u = 1

omit [OrderedField F] in
theorem cExt {a b : ComplexF F} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

-- Basic ring/algebra laws
theorem cAdd_comm (a b : ComplexF F) : cAdd a b = cAdd b a := by
  apply cExt <;> simp [cAdd] <;> grind

theorem cAdd_assoc (a b c : ComplexF F) : cAdd (cAdd a b) c = cAdd a (cAdd b c) := by
  apply cExt <;> simp [cAdd] <;> grind

theorem cAdd_zero (a : ComplexF F) : cAdd a cZero = a := by
  apply cExt <;> simp [cAdd, cZero] <;> grind

theorem cZero_add (a : ComplexF F) : cAdd cZero a = a := by
  apply cExt <;> simp [cAdd, cZero] <;> grind

theorem cMul_comm (a b : ComplexF F) : cMul a b = cMul b a := by
  apply cExt <;> simp [cMul] <;> grind

theorem cMul_assoc (a b c : ComplexF F) : cMul (cMul a b) c = cMul a (cMul b c) := by
  apply cExt <;> simp [cMul] <;> grind

theorem cMul_one (a : ComplexF F) : cMul a cOne = a := by
  apply cExt <;> simp [cMul, cOne] <;> grind

theorem cOne_mul (a : ComplexF F) : cMul cOne a = a := by
  apply cExt <;> simp [cMul, cOne] <;> grind

theorem cMul_zero (a : ComplexF F) : cMul a cZero = cZero := by
  apply cExt <;> simp [cMul, cZero] <;> grind

theorem cZero_mul (a : ComplexF F) : cMul cZero a = cZero := by
  apply cExt <;> simp [cMul, cZero] <;> grind

theorem cMul_add (a b c : ComplexF F) : cMul a (cAdd b c) = cAdd (cMul a b) (cMul a c) := by
  apply cExt <;> simp [cMul, cAdd] <;> grind

theorem cAdd_mul (a b c : ComplexF F) : cMul (cAdd a b) c = cAdd (cMul a c) (cMul b c) := by
  apply cExt <;> simp [cMul, cAdd] <;> grind

-- Conjugation laws
theorem cConj_conj (a : ComplexF F) : cConj (cConj a) = a := by
  apply cExt <;> simp [cConj] <;> grind

theorem cConj_zero : cConj (cZero (F := F)) = cZero := by
  apply cExt <;> simp [cConj, cZero] <;> grind

theorem cConj_one : cConj (cOne (F := F)) = cOne := by
  apply cExt <;> simp [cConj, cOne] <;> grind

theorem cConj_add (a b : ComplexF F) : cConj (cAdd a b) = cAdd (cConj a) (cConj b) := by
  apply cExt <;> simp [cConj, cAdd] <;> grind

theorem cConj_mul (a b : ComplexF F) : cConj (cMul a b) = cMul (cConj a) (cConj b) := by
  apply cExt <;> simp [cConj, cMul] <;> grind

theorem cConj_smul (r : F) (a : ComplexF F) : cConj (cSmul r a) = cSmul r (cConj a) := by
  apply cExt <;> simp [cConj, cSmul] <;> grind

-- Real scalar multiplication laws
theorem cSmul_one (a : ComplexF F) : cSmul (1 : F) a = a := by
  apply cExt <;> simp [cSmul] <;> grind

theorem cSmul_zero (a : ComplexF F) : cSmul (0 : F) a = cZero := by
  apply cExt <;> simp [cSmul, cZero] <;> grind

theorem cSmul_cZero (r : F) : cSmul r (cZero (F := F)) = cZero := by
  apply cExt <;> simp [cSmul, cZero] <;> grind

theorem cSmul_add (r : F) (a b : ComplexF F) :
    cSmul r (cAdd a b) = cAdd (cSmul r a) (cSmul r b) := by
  apply cExt <;> simp [cSmul, cAdd] <;> grind

theorem cSmul_smul (r s : F) (a : ComplexF F) :
    cSmul r (cSmul s a) = cSmul (r * s) a := by
  apply cExt <;> simp [cSmul] <;> grind

theorem cSmul_mul_left (r : F) (a b : ComplexF F) :
    cMul (cSmul r a) b = cSmul r (cMul a b) := by
  apply cExt <;> simp [cSmul, cMul] <;> grind

theorem cSmul_mul_right (r : F) (a b : ComplexF F) :
    cMul a (cSmul r b) = cSmul r (cMul a b) := by
  apply cExt <;> simp [cSmul, cMul] <;> grind

-- Squared modulus & U(1) unit circle laws
theorem cNormSq_nonneg (a : ComplexF F) : 0 ≤ cNormSq a := by
  unfold cNormSq
  have h1 := OF.sq_nonneg a.re
  have h2 := OF.sq_nonneg a.im
  grind

theorem cNormSq_zero : cNormSq (cZero (F := F)) = 0 := by
  simp [cNormSq, cZero]; grind

theorem cNormSq_one : cNormSq (cOne (F := F)) = 1 := by
  simp [cNormSq, cOne]; grind

theorem cNormSq_eq_zero_iff (a : ComplexF F) : cNormSq a = 0 ↔ a = cZero := by
  constructor
  · intro h
    unfold cNormSq at h
    have h1 := OF.sq_nonneg a.re
    have h2 := OF.sq_nonneg a.im
    have hre0 : a.re = 0 := by
      by_cases hr : a.re = 0
      · exact hr
      · have hp := OF.sq_pos hr; grind
    have him0 : a.im = 0 := by
      by_cases hi : a.im = 0
      · exact hi
      · have hp := OF.sq_pos hi; grind
    exact cExt hre0 him0
  · intro h; subst h; exact cNormSq_zero

theorem cNormSq_pos_of_ne_zero {a : ComplexF F} (ha : a ≠ cZero) : 0 < cNormSq a := by
  have hnn := cNormSq_nonneg a
  have hne : cNormSq a ≠ 0 := fun h => ha ((cNormSq_eq_zero_iff a).mp h)
  grind

theorem cNormSq_conj (a : ComplexF F) : cNormSq (cConj a) = cNormSq a := by
  simp [cNormSq, cConj] <;> grind

theorem cNormSq_smul (r : F) (a : ComplexF F) : cNormSq (cSmul r a) = (r * r) * cNormSq a := by
  simp [cNormSq, cSmul] <;> grind

theorem cNormSq_mul (a b : ComplexF F) : cNormSq (cMul a b) = cNormSq a * cNormSq b := by
  simp [cNormSq, cMul] <;> grind

theorem cMul_conj (a : ComplexF F) : cMul a (cConj a) = ⟨cNormSq a, 0⟩ := by
  apply cExt <;> simp [cMul, cConj, cNormSq] <;> grind

theorem cConj_mul_self (a : ComplexF F) : cMul (cConj a) a = ⟨cNormSq a, 0⟩ := by
  rw [cMul_comm]; exact cMul_conj a

theorem cUnit_mul_conj {u : ComplexF F} (hu : cIsUnit u) : cMul u (cConj u) = cOne := by
  rw [cMul_conj, hu]; rfl

theorem cUnit_conj_mul {u : ComplexF F} (hu : cIsUnit u) : cMul (cConj u) u = cOne := by
  rw [cMul_comm]; exact cUnit_mul_conj hu

theorem cIsUnit_one : cIsUnit (cOne (F := F)) := cNormSq_one

theorem cIsUnit_conj {u : ComplexF F} (hu : cIsUnit u) : cIsUnit (cConj u) := by
  unfold cIsUnit at *; rw [cNormSq_conj]; exact hu

theorem cIsUnit_mul {u v : ComplexF F} (hu : cIsUnit u) (hv : cIsUnit v) :
    cIsUnit (cMul u v) := by
  unfold cIsUnit at *; rw [cNormSq_mul, hu, hv]; grind

theorem cNormSq_unit_mul {u : ComplexF F} (hu : cIsUnit u) (a : ComplexF F) :
    cNormSq (cMul u a) = cNormSq a := by
  rw [cNormSq_mul, hu]; grind

-- Natural and signed-conjugate integer powers
def cPowNat (u : ComplexF F) : Nat → ComplexF F
  | 0 => cOne
  | n + 1 => cMul u (cPowNat u n)

theorem cPowNat_zero (u : ComplexF F) : cPowNat u 0 = cOne := rfl
theorem cPowNat_one (u : ComplexF F) : cPowNat u 1 = u := cMul_one u
theorem cPowNat_succ (u : ComplexF F) (n : Nat) : cPowNat u (n + 1) = cMul u (cPowNat u n) := rfl

theorem cPowNat_add (u : ComplexF F) (m n : Nat) :
    cPowNat u (m + n) = cMul (cPowNat u m) (cPowNat u n) := by
  induction m with
  | zero => simp [cPowNat, cOne_mul]
  | succ k ih =>
    have hsucc : k + 1 + n = (k + n) + 1 := by omega
    rw [hsucc, cPowNat_succ, cPowNat_succ, ih, cMul_assoc]

theorem cPowNat_mul (u : ComplexF F) (m n : Nat) :
    cPowNat u (m * n) = cPowNat (cPowNat u m) n := by
  induction n with
  | zero => simp [cPowNat]
  | succ k ih =>
    have hmul : m * (k + 1) = m + m * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul, cPowNat_add, cPowNat_succ, ih]

theorem cPowNat_conj (u : ComplexF F) (n : Nat) :
    cConj (cPowNat u n) = cPowNat (cConj u) n := by
  induction n with
  | zero => exact cConj_one
  | succ k ih => rw [cPowNat_succ, cConj_mul, ih, cPowNat_succ]

theorem cPowNat_cMul (u v : ComplexF F) (n : Nat) :
    cPowNat (cMul u v) n = cMul (cPowNat u n) (cPowNat v n) := by
  induction n with
  | zero => simp [cPowNat, cOne_mul]
  | succ k ih =>
    rw [cPowNat_succ, cPowNat_succ, cPowNat_succ, ih]
    -- (u*v)*(u^k * v^k) = (u*u^k)*(v*v^k)
    rw [cMul_assoc, ← cMul_assoc v (cPowNat u k), cMul_comm v (cPowNat u k),
        cMul_assoc (cPowNat u k) v, ← cMul_assoc]

theorem cPowNat_unit {u : ComplexF F} (hu : cIsUnit u) (n : Nat) :
    cIsUnit (cPowNat u n) := by
  induction n with
  | zero => exact cIsUnit_one
  | succ k ih => exact cIsUnit_mul hu ih

/-- Signed power using conjugation for negative exponents:
    `cPowInt u (n : Nat) = u^n`, `cPowInt u (-(n+1)) = conj(u)^(n+1)`.
    On the unit circle `|u| = 1`, this is the exact group homomorphism `ℤ → U(1)`.
    Crucially, `cPowInt (u * U) k = cPowInt u k * cPowInt U k` holds EVEN when `|U| < 1`
    (such as `ε > 0`-regularized gauge links). -/
def cPowInt (u : ComplexF F) : Int → ComplexF F
  | Int.ofNat n => cPowNat u n
  | Int.negSucc n => cConj (cPowNat u (n + 1))

theorem cPowInt_zero (u : ComplexF F) : cPowInt u 0 = cOne := rfl

theorem cPowInt_one (u : ComplexF F) : cPowInt u 1 = u := cMul_one u

theorem cMul_four_swap (a b c d : ComplexF F) :
    cMul (cMul a b) (cMul c d) = cMul (cMul a c) (cMul b d) := by
  apply cExt <;> simp [cMul] <;> grind

theorem cPowInt_ofNat (u : ComplexF F) (n : Nat) : cPowInt u (n : Int) = cPowNat u n := rfl

theorem cPowInt_neg (u : ComplexF F) (k : Int) :
    cPowInt u (-k) = cConj (cPowInt u k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact cConj_one.symm
    | succ m => rfl
  | negSucc n =>
    change cPowNat u (n + 1) = cConj (cConj (cPowNat u (n + 1)))
    exact (cConj_conj _).symm

theorem cPowInt_conj (u : ComplexF F) (k : Int) :
    cConj (cPowInt u k) = cPowInt (cConj u) k := by
  cases k with
  | ofNat n => exact cPowNat_conj u n
  | negSucc n =>
    simp [cPowInt, cConj_conj, cPowNat_conj]

theorem cPowInt_cMul (u v : ComplexF F) (k : Int) :
    cPowInt (cMul u v) k = cMul (cPowInt u k) (cPowInt v k) := by
  cases k with
  | ofNat n => exact cPowNat_cMul u v n
  | negSucc n =>
    simp [cPowInt, cPowNat_cMul, cConj_mul]

theorem cPowInt_unit {u : ComplexF F} (hu : cIsUnit u) (k : Int) :
    cIsUnit (cPowInt u k) := by
  cases k with
  | ofNat n => exact cPowNat_unit hu n
  | negSucc n => exact cIsUnit_conj (cPowNat_unit hu (n + 1))

private theorem cPowNat_mul_conj_cancel {u : ComplexF F} (hu : cIsUnit u) :
    ∀ m n : Nat,
      cMul (cPowNat u m) (cConj (cPowNat u n)) = cPowInt u ((m : Int) - (n : Int)) := by
  intro m n
  by_cases h : n ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have hdiff : (m : Int) - (n : Int) = (d : Int) := by omega
    rw [hdiff, cPowInt_ofNat, hd, cPowNat_add, cMul_comm (cPowNat u n) (cPowNat u d),
        cMul_assoc, cUnit_mul_conj (cPowNat_unit hu n), cMul_one]
  · have hlt : m < n := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hdiff : (m : Int) - (n : Int) = Int.negSucc d := by omega
    rw [hdiff]
    change cMul (cPowNat u m) (cConj (cPowNat u n)) = cConj (cPowNat u (d + 1))
    have hn : n = m + (d + 1) := by omega
    rw [hn, cPowNat_add, cConj_mul, ← cMul_assoc,
        cUnit_mul_conj (cPowNat_unit hu m), cOne_mul]

theorem cPowInt_add {u : ComplexF F} (hu : cIsUnit u) (a b : Int) :
    cPowInt u (a + b) = cMul (cPowInt u a) (cPowInt u b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change cPowNat u (m + n) = cMul (cPowNat u m) (cPowNat u n)
      exact cPowNat_add u m n
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp [Int.negSucc_eq]; omega
      rw [h]
      exact (cPowNat_mul_conj_cancel hu m (n + 1)).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp [Int.negSucc_eq]; omega
      rw [h, cMul_comm]
      exact (cPowNat_mul_conj_cancel hu n (m + 1)).symm
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change cConj (cPowNat u (m + n + 1 + 1)) =
        cMul (cConj (cPowNat u (m + 1))) (cConj (cPowNat u (n + 1)))
      have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [heq, cPowNat_add, cConj_mul]

theorem cPowInt_sub {u : ComplexF F} (hu : cIsUnit u) (a b : Int) :
    cPowInt u (a - b) = cMul (cPowInt u a) (cConj (cPowInt u b)) := by
  have h : a - b = a + (-b) := by omega
  rw [h, cPowInt_add hu, cPowInt_neg]

theorem cPowInt_mul_nat (u : ComplexF F) (s : Nat) (t : Int) :
    cPowInt u ((s : Int) * t) = cPowInt (cPowNat u s) t := by
  cases t with
  | ofNat n =>
    have h : (s : Int) * (Int.ofNat n) = Int.ofNat (s * n) := by rfl
    rw [h]
    exact cPowNat_mul u s n
  | negSucc n =>
    have h : (s : Int) * (Int.negSucc n) = -((s * (n + 1) : Nat) : Int) := by
      rw [Int.negSucc_eq, Int.mul_neg, Int.natCast_mul]; simp [Int.natCast_add]
    rw [h, cPowInt_neg, cPowInt_ofNat, cPowNat_mul]
    rfl

-- Finite complex sums
def cFinSum {n : Nat} (f : Fin n → ComplexF F) : ComplexF F :=
  ⟨OF.finSum (fun i => (f i).re), OF.finSum (fun i => (f i).im)⟩

theorem cFinSum_congr {n : Nat} {f g : Fin n → ComplexF F} (h : ∀ i, f i = g i) :
    cFinSum f = cFinSum g := by
  apply cExt
  · exact OF.finSum_eq_of_eq (fun i => congrArg ComplexF.re (h i))
  · exact OF.finSum_eq_of_eq (fun i => congrArg ComplexF.im (h i))

theorem cFinSum_zero (n : Nat) : cFinSum (fun _ : Fin n => (cZero (F := F))) = cZero := by
  apply cExt
  · exact OF.finSum_zero n
  · exact OF.finSum_zero n

theorem cFinSum_add {n : Nat} (f g : Fin n → ComplexF F) :
    cFinSum (fun i => cAdd (f i) (g i)) = cAdd (cFinSum f) (cFinSum g) := by
  apply cExt
  · exact OF.finSum_add _ _
  · exact OF.finSum_add _ _

theorem cFinSum_smul {n : Nat} (r : F) (f : Fin n → ComplexF F) :
    cFinSum (fun i => cSmul r (f i)) = cSmul r (cFinSum f) := by
  apply cExt
  · exact OF.finSum_mul_left r _
  · exact OF.finSum_mul_left r _

theorem cFinSum_mul_left {n : Nat} (a : ComplexF F) (f : Fin n → ComplexF F) :
    cFinSum (fun i => cMul a (f i)) = cMul a (cFinSum f) := by
  apply cExt
  · simp only [cFinSum, cMul]
    rw [OF.finSum_sub, OF.finSum_mul_left, OF.finSum_mul_left]
  · simp only [cFinSum, cMul]
    rw [OF.finSum_add, OF.finSum_mul_left, OF.finSum_mul_left]

theorem cFinSum_mul_right {n : Nat} (f : Fin n → ComplexF F) (a : ComplexF F) :
    cFinSum (fun i => cMul (f i) a) = cMul (cFinSum f) a := by
  rw [cMul_comm, ← cFinSum_mul_left]
  exact cFinSum_congr (fun i => cMul_comm (f i) a)

theorem cFinSum_conj {n : Nat} (f : Fin n → ComplexF F) :
    cFinSum (fun i => cConj (f i)) = cConj (cFinSum f) := by
  apply cExt
  · rfl
  · simp only [cFinSum, cConj]
    have h1 : OF.finSum (fun i => -(f i).im) = OF.finSum (fun i => (-1 : F) * (f i).im) :=
      OF.finSum_eq_of_eq (fun i => by grind)
    rw [h1, OF.finSum_mul_left]
    grind

/-- Hermitian inner product `u† v = ∑_i conj(u_i) * v_i`. -/
def cHermDot {d : Nat} (u v : Fin d → ComplexF F) : ComplexF F :=
  cFinSum (fun i => cMul (cConj (u i)) (v i))

theorem cHermDot_phase_scale {d : Nat} (α β : ComplexF F) (u v : Fin d → ComplexF F) :
    cHermDot (fun i => cMul α (u i)) (fun i => cMul β (v i)) =
      cMul (cMul (cConj α) β) (cHermDot u v) := by
  unfold cHermDot
  rw [← cFinSum_mul_left]
  apply cFinSum_congr
  intro i
  rw [cConj_mul]
  -- (conj α * conj (u i)) * (β * v i) = (conj α * β) * (conj (u i) * v i)
  rw [cMul_assoc, ← cMul_assoc (cConj (u i)) β, cMul_comm (cConj (u i)) β,
      cMul_assoc β, ← cMul_assoc]

end ComplexAlg
end FormalProofs
