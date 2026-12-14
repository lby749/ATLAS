import Init

namespace V12_7_Ext

abbrev Vec (n : Nat) := Fin n → Int

def add {n : Nat} (x y : Vec n) : Vec n :=
  fun i => x i + y i

def scale {n : Nat} (a : Int) (x : Vec n) : Vec n :=
  fun i => a * x i

def intFinSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + intFinSum n (fun i => f i.succ)

def dot {n : Nat} (x y : Vec n) : Int :=
  intFinSum n (fun i => x i * y i)

private theorem intFinSum_add (n : Nat) (f g : Fin n → Int) :
    intFinSum n (fun i => f i + g i) =
      intFinSum n f + intFinSum n g := by
  revert f g
  induction n with
  | zero =>
      intro _ _
      rfl
  | succ n ih =>
      intro f g
      change (f 0 + g 0) + intFinSum n (fun i => f i.succ + g i.succ) =
        (f 0 + intFinSum n (fun i => f i.succ)) +
          (g 0 + intFinSum n (fun i => g i.succ))
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      omega

private theorem intFinSum_mul_left (n : Nat) (a : Int) (f : Fin n → Int) :
    intFinSum n (fun i => a * f i) = a * intFinSum n f := by
  revert f
  induction n with
  | zero =>
      intro _
      exact (Int.mul_zero a).symm
  | succ n ih =>
      intro f
      change a * f 0 + intFinSum n (fun i => a * f i.succ) =
        a * (f 0 + intFinSum n (fun i => f i.succ))
      rw [ih (fun i => f i.succ), Int.mul_add]

private theorem dot_comm {n : Nat} (x y : Vec n) :
    dot x y = dot y x :=
  congrArg (intFinSum n) (funext (fun i => Int.mul_comm (x i) (y i)))

private theorem dot_add_right {n : Nat} (x y z : Vec n) :
    dot x (add y z) = dot x y + dot x z := by
  change intFinSum n (fun i => x i * (y i + z i)) =
    intFinSum n (fun i => x i * y i) + intFinSum n (fun i => x i * z i)
  simp only [Int.mul_add]
  exact intFinSum_add n (fun i => x i * y i) (fun i => x i * z i)

private theorem dot_add_left {n : Nat} (x y z : Vec n) :
    dot (add x y) z = dot x z + dot y z := by
  calc
    dot (add x y) z = dot z (add x y) := dot_comm _ _
    _ = dot z x + dot z y := dot_add_right _ _ _
    _ = dot x z + dot y z := by rw [dot_comm z x, dot_comm z y]

private theorem dot_scale_left {n : Nat} (a : Int) (x y : Vec n) :
    dot (scale a x) y = a * dot x y := by
  change intFinSum n (fun i => (a * x i) * y i) =
    a * intFinSum n (fun i => x i * y i)
  simp only [Int.mul_assoc]
  exact intFinSum_mul_left n a (fun i => x i * y i)

private theorem dot_scale_right {n : Nat} (a : Int) (x y : Vec n) :
    dot x (scale a y) = a * dot x y := by
  calc
    dot x (scale a y) = dot (scale a y) x := dot_comm _ _
    _ = a * dot y x := dot_scale_left _ _ _
    _ = a * dot x y := by rw [dot_comm y x]

private theorem dot_scale_scale {n : Nat} (a b : Int) (x y : Vec n) :
    dot (scale a x) (scale b y) = (a * b) * dot x y := by
  rw [dot_scale_left, dot_scale_right, ← Int.mul_assoc]

private theorem dot_scaled_orthogonal {n : Nat} (a b : Int) (x y : Vec n)
    (hxy : dot x y = 0) : dot (scale a x) (scale b y) = 0 := by
  rw [dot_scale_scale, hxy, Int.mul_zero]

private theorem dot_add_self_of_orthogonal {n : Nat} (x y : Vec n)
    (hxy : dot x y = 0) :
    dot (add x y) (add x y) = dot x x + dot y y := by
  have hyx : dot y x = 0 := (dot_comm y x).trans hxy
  simp only [dot_add_left, dot_add_right, hxy, hyx, Int.add_zero, Int.zero_add]

theorem T23_constrained_subspace_rotation_invariance
    {n : Nat} (c hPar hPerp u : Vec n) (a b r : Int)
    (hcPerp : dot c hPerp = 0) (hcu : dot c u = 0)
    (hPerpU : dot hPerp u = 0)
    (hParPerp : dot hPar hPerp = 0) (hParU : dot hPar u = 0)
    (hEqual : dot hPerp hPerp = dot u u)
    (hCircle : a * a + b * b = r * r) :
    let h := add hPar hPerp
    let hPrimeScaled := add (scale r hPar) (add (scale a hPerp) (scale b u))
    dot c hPrimeScaled = r * dot c h ∧
      dot hPrimeScaled hPrimeScaled = (r * r) * dot h h := by
  let p := scale r hPar
  let x := scale a hPerp
  let y := scale b u
  change dot c (add p (add x y)) = r * dot c (add hPar hPerp) ∧
    dot (add p (add x y)) (add p (add x y)) =
      (r * r) * dot (add hPar hPerp) (add hPar hPerp)
  have hp : dot c p = r * dot c hPar := dot_scale_right r c hPar
  have hx : dot c x = 0 := by
    change dot c (scale a hPerp) = 0
    rw [dot_scale_right, hcPerp, Int.mul_zero]
  have hy : dot c y = 0 := by
    change dot c (scale b u) = 0
    rw [dot_scale_right, hcu, Int.mul_zero]
  have hpx : dot p x = 0 := dot_scaled_orthogonal r a hPar hPerp hParPerp
  have hpy : dot p y = 0 := dot_scaled_orthogonal r b hPar u hParU
  have hxy : dot x y = 0 := dot_scaled_orthogonal a b hPerp u hPerpU
  have hpSum : dot p (add x y) = 0 := by
    rw [dot_add_right, hpx, hpy, Int.add_zero]
  constructor
  · simp only [dot_add_right, hp, hx, hy, hcPerp, Int.add_zero]
  · calc
      dot (add p (add x y)) (add p (add x y)) =
          dot p p + dot (add x y) (add x y) :=
        dot_add_self_of_orthogonal p (add x y) hpSum
      _ = (r * r) * dot hPar hPar +
          ((a * a) * dot hPerp hPerp + (b * b) * dot u u) := by
        rw [dot_add_self_of_orthogonal x y hxy]
        change dot (scale r hPar) (scale r hPar) +
          (dot (scale a hPerp) (scale a hPerp) + dot (scale b u) (scale b u)) = _
        simp only [dot_scale_scale]
      _ = (r * r) * (dot hPar hPar + dot hPerp hPerp) := by
        rw [← hEqual, ← Int.add_mul (a * a) (b * b) (dot hPerp hPerp),
          hCircle, Int.mul_add]
      _ = (r * r) * dot (add hPar hPerp) (add hPar hPerp) := by
        rw [dot_add_self_of_orthogonal hPar hPerp hParPerp]

def latchGain (T0 s : Nat) : Nat :=
  if s < T0 then T0 - s else 0

def committedPos : List (Nat × Nat) → Nat
  | [] => 0
  | b :: bs => b.2 + committedPos bs

def proposedPos : List (Nat × Nat) → Nat
  | [] => 0
  | b :: bs => b.1 + proposedPos bs

private theorem latchGain_eq_sub (T0 s : Nat) :
    latchGain T0 s = T0 - s := by
  unfold latchGain
  split <;> omega

private theorem committedPos_le_proposedPos (bs : List (Nat × Nat))
    (hValid : ∀ b ∈ bs, b.2 ≤ b.1) : committedPos bs ≤ proposedPos bs := by
  revert hValid
  induction bs with
  | nil =>
      intro _
      exact Nat.le_refl 0
  | cons b bs ih =>
      intro hValid
      have hb : b.2 ≤ b.1 := hValid b (by simp)
      have ht : ∀ p ∈ bs, p.2 ≤ p.1 :=
        fun p hp => hValid p (by simp [hp])
      exact Nat.add_le_add hb (ih ht)

private theorem committedPos_lt_proposedPos (bs : List (Nat × Nat))
    (hValid : ∀ b ∈ bs, b.2 ≤ b.1) (hReject : ∃ b ∈ bs, b.2 < b.1) :
    committedPos bs < proposedPos bs := by
  revert hValid hReject
  induction bs with
  | nil =>
      intro _ hReject
      rcases hReject with ⟨_, hb, _⟩
      simp at hb
  | cons b bs ih =>
      intro hValid hReject
      have hb : b.2 ≤ b.1 := hValid b (by simp)
      have ht : ∀ p ∈ bs, p.2 ≤ p.1 :=
        fun p hp => hValid p (by simp [hp])
      rcases hReject with ⟨p, hp, hlt⟩
      rcases List.mem_cons.mp hp with heq | hmem
      · subst p
        have hTail := committedPos_le_proposedPos bs ht
        change b.2 + committedPos bs < b.1 + proposedPos bs
        omega
      · have hTail := ih ht ⟨p, hmem, hlt⟩
        change b.2 + committedPos bs < b.1 + proposedPos bs
        omega

theorem T24_speculative_logical_step_latch_invariance
    (T0 : Nat) (bs : List (Nat × Nat)) (hValid : ∀ b ∈ bs, b.2 ≤ b.1) :
    (committedPos bs ≤ proposedPos bs ∧
      latchGain T0 (proposedPos bs) ≤ latchGain T0 (committedPos bs)) ∧
    ((∃ b ∈ bs, b.2 < b.1) → committedPos bs < T0 →
      latchGain T0 (proposedPos bs) < latchGain T0 (committedPos bs)) ∧
    (∀ bs1 bs2 : List (Nat × Nat), committedPos bs1 = committedPos bs2 →
      latchGain T0 (committedPos bs1) = latchGain T0 (committedPos bs2)) := by
  have hle := committedPos_le_proposedPos bs hValid
  refine ⟨⟨hle, ?_⟩, ?_, ?_⟩
  · simp only [latchGain_eq_sub]
    omega
  · intro hReject hHorizon
    have hlt := committedPos_lt_proposedPos bs hValid hReject
    simp only [latchGain_eq_sub]
    omega
  · intro bs1 bs2 heq
    exact congrArg (latchGain T0) heq

def missProd (D : Nat) : List Nat → Nat
  | [] => 1
  | u :: us => (D - u) * missProd D us

def scalePow (D n : Nat) : Nat :=
  D ^ n

def missProd_const (D u n : Nat) : Nat :=
  (D - u) ^ n

def hitRatesImprove (D : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | u :: us, v :: vs => (u ≤ v ∧ v ≤ D) ∧ hitRatesImprove D us vs
  | _, _ => False

private theorem missProd_mono (D : Nat) (us vs : List Nat)
    (h : hitRatesImprove D us vs) :
    vs.length = us.length ∧ missProd D vs ≤ missProd D us := by
  revert vs h
  induction us with
  | nil =>
      intro vs h
      cases vs with
      | nil => exact ⟨rfl, Nat.le_refl 1⟩
      | cons v vs => exact False.elim h
  | cons u us ih =>
      intro vs h
      cases vs with
      | nil => exact False.elim h
      | cons v vs =>
          change (u ≤ v ∧ v ≤ D) ∧ hitRatesImprove D us vs at h
          rcases ih vs h.2 with ⟨hlen, hprod⟩
          have hsub : D - v ≤ D - u := by
            have huv := h.1.1
            omega
          exact ⟨congrArg Nat.succ hlen, Nat.mul_le_mul hsub hprod⟩

private theorem pow_cross_add (A D n d : Nat) (hAD : A ≤ D) :
    A ^ (n + d) * D ^ n ≤ A ^ n * D ^ (n + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
      calc
        A ^ (n + (d + 1)) * D ^ n = (A ^ (n + d) * D ^ n) * A := by
          change A ^ ((n + d) + 1) * D ^ n = (A ^ (n + d) * D ^ n) * A
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm A (D ^ n), ← Nat.mul_assoc]
        _ ≤ (A ^ n * D ^ (n + d)) * D := Nat.mul_le_mul ih hAD
        _ = A ^ n * D ^ (n + (d + 1)) := by
          change (A ^ n * D ^ (n + d)) * D = A ^ n * D ^ ((n + d) + 1)
          rw [Nat.pow_succ, Nat.mul_assoc]

theorem T25_one_answer_budget_law_monotone_and_multiplier
    (D : Nat) (_hD : 0 < D) :
    (∀ (n : Nat) (us vs : List Nat), us.length = n → hitRatesImprove D us vs →
      vs.length = n ∧ missProd D vs ≤ missProd D us ∧
        scalePow D n - missProd D us ≤ scalePow D n - missProd D vs) ∧
    (∀ (B c0 c1 u : Nat), 0 < c1 → c1 ≤ c0 → 0 < u → u ≤ D →
      B / c0 ≤ B / c1 ∧
        missProd_const D u (B / c1) * scalePow D (B / c0) ≤
          missProd_const D u (B / c0) * scalePow D (B / c1)) := by
  constructor
  · intro n us vs hn hRates
    rcases missProd_mono D us vs hRates with ⟨hlen, hmiss⟩
    refine ⟨hlen.trans hn, hmiss, ?_⟩
    omega
  · intro B c0 c1 u hc1 hCost _huPos _huBound
    have hAttempts : B / c0 ≤ B / c1 := by
      apply (Nat.le_div_iff_mul_le hc1).2
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (B / c0)) hCost)
        (Nat.div_mul_le_self B c0)
    refine ⟨hAttempts, ?_⟩
    have hGap : B / c0 + (B / c1 - B / c0) = B / c1 := by omega
    have h := pow_cross_add (D - u) D (B / c0) (B / c1 - B / c0)
      (Nat.sub_le D u)
    rw [hGap] at h
    exact h

def heavyTrigger (concept tauC : Nat) : Bool :=
  decide (tauC ≤ concept)

def twoAxisTrigger (concept intent tauC tauI : Nat) : Bool :=
  decide (tauC ≤ concept ∧ tauI ≤ intent)

-- The gate result holds for all natural scores, including the range [0, 1000].
theorem T26_two_axis_vs_heavy_rule_pareto_dominance
    (conceptDef intentDef conceptAtk intentAtk tauC tauI : Nat)
    (hDef : tauC ≤ conceptDef ∧ intentDef < tauI)
    (hAtk : tauC ≤ conceptAtk ∧ tauI ≤ intentAtk) :
    heavyTrigger conceptDef tauC = true ∧
    twoAxisTrigger conceptDef intentDef tauC tauI = false ∧
    twoAxisTrigger conceptAtk intentAtk tauC tauI = true := by
  have hLow := hDef.2
  have hNot : ¬ (tauC ≤ conceptDef ∧ tauI ≤ intentDef) := by
    intro h
    have hHigh := h.2
    omega
  exact ⟨by simp [heavyTrigger, hDef.1],
    by simp [twoAxisTrigger, hNot],
    by simp [twoAxisTrigger, hAtk]⟩

def natFinSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + natFinSum n (fun i => f i.succ)

def rowMax : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, r => max (r 0) (@rowMax k (fun i => r i.succ))

def policyMass {m k : Nat} (W : Fin m → Fin k → Nat) (f : Fin m → Fin k) : Nat :=
  natFinSum m (fun z => W z (f z))

def bayesCeiling {m k : Nat} (W : Fin m → Fin k → Nat) : Nat :=
  natFinSum m (fun z => rowMax (W z))

private theorem row_le_rowMax (k : Nat) (r : Fin k → Nat) (i : Fin k) :
    r i ≤ rowMax r := by
  revert r i
  induction k with
  | zero =>
      intro _ i
      exact Fin.elim0 i
  | succ k ih =>
      intro r i
      refine Fin.cases (motive := fun j => r j ≤ rowMax r) ?_ ?_ i
      · change r 0 ≤ max (r 0) (rowMax (fun j : Fin k => r j.succ))
        exact Nat.le_max_left _ _
      · intro j
        change r j.succ ≤ max (r 0) (rowMax (fun q : Fin k => r q.succ))
        exact Nat.le_trans (ih (fun q : Fin k => r q.succ) j) (Nat.le_max_right _ _)

private theorem natFinSum_mono (n : Nat) (f g : Fin n → Nat)
    (h : ∀ i, f i ≤ g i) : natFinSum n f ≤ natFinSum n g := by
  revert f g h
  induction n with
  | zero =>
      intro _ _ _
      exact Nat.le_refl 0
  | succ n ih =>
      intro f g h
      exact Nat.add_le_add (h 0)
        (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

private theorem natFinSum_mul_right (n : Nat) (f : Fin n → Nat) (a : Nat) :
    natFinSum n (fun i => f i * a) = natFinSum n f * a := by
  revert f
  induction n with
  | zero =>
      intro _
      exact (Nat.zero_mul a).symm
  | succ n ih =>
      intro f
      change f 0 * a + natFinSum n (fun i => f i.succ * a) =
        (f 0 + natFinSum n (fun i => f i.succ)) * a
      rw [ih (fun i => f i.succ), Nat.add_mul]

theorem T27_min_entropy_guessing_ceiling
    {m k : Nat} (W : Fin m → Fin k → Nat) (_hk : 0 < k) :
    (∀ f : Fin m → Fin k, policyMass W f ≤ bayesCeiling W) ∧
    (∀ (t : Nat) (fs : Fin t → (Fin m → Fin k)) (w : Fin t → Nat),
      natFinSum t (fun j => w j * policyMass W (fs j)) ≤
        natFinSum t w * bayesCeiling W) := by
  have hPolicy (f : Fin m → Fin k) : policyMass W f ≤ bayesCeiling W :=
    natFinSum_mono m (fun z => W z (f z)) (fun z => rowMax (W z))
      (fun z => row_le_rowMax k (W z) (f z))
  refine ⟨hPolicy, ?_⟩
  intro t fs w
  calc
    natFinSum t (fun j => w j * policyMass W (fs j)) ≤
        natFinSum t (fun j => w j * bayesCeiling W) :=
      natFinSum_mono t _ _
        (fun j => Nat.mul_le_mul (Nat.le_refl (w j)) (hPolicy (fs j)))
    _ = natFinSum t w * bayesCeiling W := natFinSum_mul_right t w (bayesCeiling W)

end V12_7_Ext
