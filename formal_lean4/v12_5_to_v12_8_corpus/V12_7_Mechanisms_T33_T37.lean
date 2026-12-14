import Init

namespace WBLangV12_7_T33_T37

-- The step is 2 raised to p. Increasing p makes the grid coarser.
def dyadicStep : Nat → Int
  | 0 => 1
  | p + 1 => 2 * dyadicStep p

def inGrid (p : Nat) (x : Int) : Prop :=
  ∃ m : Int, x = m * dyadicStep p

def intAbs (z : Int) : Int :=
  if z < 0 then -z else z

def distance (x y : Int) : Int :=
  intAbs (x - y)

private theorem dyadicStep_nonneg (p : Nat) : 0 ≤ dyadicStep p := by
  induction p with
  | zero =>
    change (0 : Int) ≤ 1
    omega
  | succ p ih =>
    change 0 ≤ 2 * dyadicStep p
    omega

private theorem midpoint_left_error (m s : Int) (hs : 0 ≤ s) :
    distance ((2 * m + 1) * s) (2 * m * s) = s := by
  have he : (2 * m + 1) * s - 2 * m * s = s := by
    rw [Int.add_mul, Int.one_mul]
    omega
  have hn : ¬ s < 0 := by omega
  simp [distance, intAbs, he, hn]

private theorem midpoint_coarse_lower (m n s : Int) (hs : 0 ≤ s) :
    s ≤ distance ((2 * m + 1) * s) (2 * n * s) := by
  unfold distance intAbs
  by_cases hmn : n ≤ m
  · have hq : 0 ≤ 2 * m + 1 - 2 * n - 1 := by omega
    have hp := Int.mul_nonneg hq hs
    simp only [Int.sub_mul, Int.one_mul] at hp
    have hn : ¬ (2 * m + 1) * s - 2 * n * s < 0 := by omega
    rw [if_neg hn]
    omega
  · have hq : 0 ≤ 2 * n - (2 * m + 1) - 1 := by omega
    have hp := Int.mul_nonneg hq hs
    simp only [Int.sub_mul, Int.one_mul] at hp
    by_cases hn : (2 * m + 1) * s - 2 * n * s < 0
    · rw [if_pos hn]
      omega
    · rw [if_neg hn]
      omega

-- The step halves. Nearest-point error need not halve pointwise:
-- every attainable bound is preserved, and midpoint errors drop to zero.
theorem T33_fluid_mantissa_nested_grid_refinement (p : Nat) :
    (∀ x : Int, inGrid (p + 1) x → inGrid p x) ∧
    (∀ x m d : Int, distance x (2 * m * dyadicStep p) ≤ d →
      ∃ m' : Int, distance x (m' * dyadicStep p) ≤ d) ∧
    (∀ m : Int,
      distance ((2 * m + 1) * dyadicStep p) (2 * m * dyadicStep p) =
        dyadicStep p ∧
      (∀ n : Int, dyadicStep p ≤
        distance ((2 * m + 1) * dyadicStep p) (2 * n * dyadicStep p)) ∧
      distance ((2 * m + 1) * dyadicStep p)
        ((2 * m + 1) * dyadicStep p) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases hx with
    | intro m hm =>
      refine ⟨2 * m, ?_⟩
      calc
        x = m * (2 * dyadicStep p) := hm
        _ = (m * 2) * dyadicStep p := (Int.mul_assoc m 2 (dyadicStep p)).symm
        _ = (2 * m) * dyadicStep p := by rw [Int.mul_comm m 2]
  · intro x m d hd
    exact ⟨2 * m, hd⟩
  · intro m
    have hs := dyadicStep_nonneg p
    refine ⟨midpoint_left_error m (dyadicStep p) hs, ?_, ?_⟩
    · intro n
      exact midpoint_coarse_lower m n (dyadicStep p) hs
    · simp [distance, intAbs]

def bScore (s : Int) (flag : Bool) (delta : Int) : Int :=
  if flag = true then s + delta else s

def targetCountFrom (isTarget : Nat → Bool)
    (f : Int → Bool → Int) (tau : Int) : Nat → List Int → Nat
  | _, [] => 0
  | i, s :: ss =>
      (if isTarget i = true ∧ tau ≤ f s (isTarget i) then 1 else 0) +
        targetCountFrom isTarget f tau (i + 1) ss

private theorem targetCountFrom_mono
    (isTarget : Nat → Bool) (f g : Int → Bool → Int) (tau : Int)
    (hfg : ∀ s : Int, tau ≤ f s true → tau ≤ g s true)
    (scores : List Int) (i : Nat) :
    targetCountFrom isTarget f tau i scores ≤
      targetCountFrom isTarget g tau i scores := by
  induction scores generalizing i with
  | nil => exact Nat.le_refl 0
  | cons s ss ih =>
    have hhead :
        (if isTarget i = true ∧ tau ≤ f s (isTarget i) then (1 : Nat) else 0) ≤
        (if isTarget i = true ∧ tau ≤ g s (isTarget i) then 1 else 0) := by
      by_cases hf : isTarget i = true ∧ tau ≤ f s (isTarget i)
      · have hft : tau ≤ f s true := by
          simpa only [hf.1] using hf.2
        have hg : isTarget i = true ∧ tau ≤ g s (isTarget i) := by
          refine ⟨hf.1, ?_⟩
          simpa only [hf.1] using hfg s hft
        simp only [if_pos hf, if_pos hg, Nat.le_refl]
      · rw [if_neg hf]
        exact Nat.zero_le _
    exact Nat.add_le_add hhead (ih (i + 1))

theorem T34_wbrp_router_target_promotion_monotonicity
    (scores : List Int) (isTarget : Nat → Bool) (delta tau : Int)
    (hdelta : 0 ≤ delta) :
    (targetCountFrom isTarget (fun s _ => s) tau 0 scores ≤
      targetCountFrom isTarget (fun s flag => bScore s flag delta) tau 0 scores) ∧
    (∀ (i : Nat) (s : Int), scores[i]? = some s → isTarget i = true →
      tau ≤ s → tau ≤ bScore s (isTarget i) delta) ∧
    (∀ (i : Nat) (s : Int), scores[i]? = some s → isTarget i = false →
      bScore s (isTarget i) delta = s) := by
  have hpromote : ∀ s : Int, tau ≤ s → tau ≤ bScore s true delta := by
    intro s hs
    simp [bScore] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · exact targetCountFrom_mono isTarget (fun s _ => s)
      (fun s flag => bScore s flag delta) tau hpromote scores 0
  · intro i s _hitem ht hs
    simpa only [ht] using hpromote s hs
  · intro i s _hitem ht
    simp [bScore, ht]

-- Vector addition truncates at the shorter list. The identity below
-- uses a zero vector with exactly the length of its left operand.
def vecAdd : List Int → List Int → List Int
  | a :: as', b :: bs => (a + b) :: vecAdd as' bs
  | _, _ => []

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as' => (c * a) :: vecScale c as'

private theorem vecAdd_replicate_zero (u : List Int) :
    vecAdd u (List.replicate u.length 0) = u := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    simp [List.replicate, vecAdd, ih]

private theorem vecScale_zero (d : List Int) :
    vecScale 0 d = List.replicate d.length 0 := by
  induction d with
  | nil => rfl
  | cons a ds ih =>
    simp [List.replicate, vecScale, ih]

def gate (gA gB tau : Nat) : Nat :=
  if gA * gB < tau then 0 else gA * gB

def applyGate (h d : List Int) (gA gB tau : Nat) : List Int :=
  vecAdd h (vecScale (Int.ofNat (gate gA gB tau)) d)

theorem T35_paper1_product_deadzone_exact_zero_drift
    (h d : List Int) (gA gB tau : Nat) (hdim : h.length = d.length) :
    (gA * gB < tau → applyGate h d gA gB tau = h) ∧
    ((gA = 0 ∨ gB = 0) → 0 < tau → applyGate h d gA gB tau = h) := by
  have hdead : gA * gB < tau → applyGate h d gA gB tau = h := by
    intro hlt
    have hg : gate gA gB tau = 0 := if_pos hlt
    unfold applyGate
    rw [hg]
    change vecAdd h (vecScale 0 d) = h
    rw [vecScale_zero, ← hdim]
    exact vecAdd_replicate_zero h
  refine ⟨hdead, ?_⟩
  intro hz ht
  apply hdead
  cases hz with
  | inl ha => simpa [ha] using ht
  | inr hb => simpa [hb] using ht

-- This predicate checks both the row count and every corresponding row length.
def sameShape : List (List Int) → List (List Int) → Prop
  | [], [] => True
  | w :: ws, d :: ds => w.length = d.length ∧ sameShape ws ds
  | _, _ => False

def matAdd : List (List Int) → List (List Int) → List (List Int)
  | w :: ws, d :: ds => vecAdd w d :: matAdd ws ds
  | _, _ => []

def dot : List Int → List Int → Int
  | a :: as', t :: ts => a * t + dot as' ts
  | _, _ => 0

def matVec : List (List Int) → List Int → List Int
  | [], _ => []
  | w :: ws, x => dot w x :: matVec ws x

private theorem vecAdd_length (w d : List Int) (hdim : w.length = d.length) :
    (vecAdd w d).length = w.length := by
  induction w generalizing d with
  | nil => cases d <;> rfl
  | cons a ws ih =>
    cases d with
    | nil => simp at hdim
    | cons b ds =>
      have ht : ws.length = ds.length := Nat.succ.inj hdim
      simp only [vecAdd, List.length_cons, ih ds ht]

private theorem dot_vecAdd (w d x : List Int) (hdim : w.length = d.length) :
    dot (vecAdd w d) x = dot w x + dot d x := by
  induction w generalizing d x with
  | nil =>
    cases d with
    | nil => cases x <;> rfl
    | cons b ds => simp at hdim
  | cons a ws ih =>
    cases d with
    | nil => simp at hdim
    | cons b ds =>
      have ht : ws.length = ds.length := Nat.succ.inj hdim
      cases x with
      | nil => rfl
      | cons t ts =>
        simp only [vecAdd, dot, Int.add_mul, ih ds ts ht]
        omega

private theorem sameShape_length (W Delta : List (List Int))
    (hdim : sameShape W Delta) : W.length = Delta.length := by
  induction W generalizing Delta with
  | nil =>
    cases Delta with
    | nil => rfl
    | cons d ds => exact False.elim hdim
  | cons w ws ih =>
    cases Delta with
    | nil => exact False.elim hdim
    | cons d ds =>
      change w.length = d.length ∧ sameShape ws ds at hdim
      exact congrArg Nat.succ (ih ds hdim.2)

private theorem matVec_length (W : List (List Int)) (x : List Int) :
    (matVec W x).length = W.length := by
  induction W with
  | nil => rfl
  | cons w ws ih => simp only [matVec, List.length_cons, ih]

private theorem matAdd_spec (W Delta : List (List Int)) (x : List Int)
    (hdim : sameShape W Delta) :
    (matAdd W Delta).length = W.length ∧
    sameShape W (matAdd W Delta) ∧
    matVec (matAdd W Delta) x = vecAdd (matVec W x) (matVec Delta x) := by
  induction W generalizing Delta with
  | nil =>
    cases Delta with
    | nil => exact ⟨rfl, True.intro, rfl⟩
    | cons d ds => exact False.elim hdim
  | cons w ws ih =>
    cases Delta with
    | nil => exact False.elim hdim
    | cons d ds =>
      change w.length = d.length ∧ sameShape ws ds at hdim
      have ht := ih ds hdim.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [matAdd, List.length_cons, ht.1]
      · change w.length = (vecAdd w d).length ∧ sameShape ws (matAdd ws ds)
        exact ⟨(vecAdd_length w d hdim.1).symm, ht.2.1⟩
      · change
          dot (vecAdd w d) x :: matVec (matAdd ws ds) x =
            (dot w x + dot d x) :: vecAdd (matVec ws x) (matVec ds x)
        rw [dot_vecAdd w d x hdim.1, ht.2.2]

theorem T36_zero_param_expansion_and_protected_noninterference
    (W Delta : List (List Int)) (x : List Int) (hdim : sameShape W Delta) :
    (matAdd W Delta).length = W.length ∧
    sameShape W (matAdd W Delta) ∧
    (matVec Delta x = List.replicate Delta.length 0 →
      matVec (matAdd W Delta) x = matVec W x) := by
  have hs := matAdd_spec W Delta x hdim
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro hprotected
  have hlen : Delta.length = (matVec W x).length :=
    (sameShape_length W Delta hdim).symm.trans (matVec_length W x).symm
  calc
    matVec (matAdd W Delta) x = vecAdd (matVec W x) (matVec Delta x) := hs.2.2
    _ = vecAdd (matVec W x) (List.replicate (matVec W x).length 0) := by
      rw [hprotected, hlen]
    _ = matVec W x := vecAdd_replicate_zero _

-- With denominator D shared by p and alpha, it cancels from the comparison.
def holmPass (M : Nat) (p : Nat → Nat) (alpha i : Nat) : Prop :=
  p i * (M - i) ≤ alpha

def holmRejects (M : Nat) (p : Nat → Nat) (alpha i : Nat) : Prop :=
  i < M ∧ ∀ j : Nat, j ≤ i → holmPass M p alpha j

def trueNullCount (isTrueNull : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => trueNullCount isTrueNull n +
      (if isTrueNull n = true then 1 else 0)

private theorem trueNullCount_le_suffix (isTrueNull : Nat → Bool) (i0 : Nat)
    (hbefore : ∀ j : Nat, j < i0 → isTrueNull j = false) (M : Nat) :
    trueNullCount isTrueNull M ≤ M - i0 := by
  induction M with
  | zero => simp [trueNullCount]
  | succ n ih =>
    by_cases hn : n < i0
    · have hf := hbefore n hn
      simp [trueNullCount, hf] <;> omega
    · have hbit : (if isTrueNull n = true then (1 : Nat) else 0) ≤ 1 := by
        by_cases ht : isTrueNull n = true
        · simp [ht]
        · simp [ht]
      change trueNullCount isTrueNull n +
        (if isTrueNull n = true then 1 else 0) ≤ n + 1 - i0
      omega

private theorem one_le_trueNullCount (isTrueNull : Nat → Bool) (i : Nat)
    (htrue : isTrueNull i = true) (M : Nat) (hi : i < M) :
    1 ≤ trueNullCount isTrueNull M := by
  induction M with
  | zero => omega
  | succ n ih =>
    change 1 ≤ trueNullCount isTrueNull n + (if isTrueNull n = true then 1 else 0)
    by_cases hin : i < n
    · have hn := ih hin
      omega
    · have he : i = n := by omega
      have ht : isTrueNull n = true := by simpa only [he] using htrue
      rw [if_pos ht]
      omega

-- This is the deterministic reduction for FWER control. Valid true-null
-- p-values and the union bound supply the probability bound.
theorem T37_holm_bonferroni_stepdown_fwer_bound
    (M D alpha i0 k0 : Nat) (p : Nat → Nat) (isTrueNull : Nat → Bool)
    (_hD : 0 < D) (_halpha : alpha ≤ D)
    (_hp : ∀ i : Nat, i < M → p i ≤ D)
    (_hordered : ∀ i j : Nat, i ≤ j → j < M → p i ≤ p j)
    (hfirst : i0 < M ∧ isTrueNull i0 = true ∧
      ∀ j : Nat, j < i0 → isTrueNull j = false)
    (hk0 : k0 = trueNullCount isTrueNull M) :
    (holmPass M p alpha i0 → p i0 * k0 ≤ alpha) ∧
    (1 ≤ k0 ∧ k0 ≤ M - i0) ∧
    ((∃ i : Nat, isTrueNull i = true ∧ holmRejects M p alpha i) →
      ∃ j : Nat, j < M ∧ isTrueNull j = true ∧ p j * k0 ≤ alpha) := by
  have hfit : k0 ≤ M - i0 := by
    rw [hk0]
    exact trueNullCount_le_suffix isTrueNull i0 hfirst.2.2 M
  have hpos : 1 ≤ k0 := by
    rw [hk0]
    exact one_le_trueNullCount isTrueNull i0 hfirst.2.1 M hfirst.1
  have hbound : holmPass M p alpha i0 → p i0 * k0 ≤ alpha := by
    intro hpass
    exact Nat.le_trans (Nat.mul_le_mul_left (p i0) hfit) hpass
  refine ⟨hbound, ⟨hpos, hfit⟩, ?_⟩
  intro h
  cases h with
  | intro i hi =>
    have hle : i0 ≤ i := by
      by_cases hlt : i < i0
      · have hf := hfirst.2.2 i hlt
        rw [hi.1] at hf
        cases hf
      · omega
    exact ⟨i0, hfirst.1, hfirst.2.1, hbound (hi.2.2 i0 hle)⟩

end WBLangV12_7_T33_T37

#print axioms WBLangV12_7_T33_T37.T33_fluid_mantissa_nested_grid_refinement
#print axioms WBLangV12_7_T33_T37.T34_wbrp_router_target_promotion_monotonicity
#print axioms WBLangV12_7_T33_T37.T35_paper1_product_deadzone_exact_zero_drift
#print axioms WBLangV12_7_T33_T37.T36_zero_param_expansion_and_protected_noninterference
#print axioms WBLangV12_7_T33_T37.T37_holm_bonferroni_stepdown_fwer_bound
