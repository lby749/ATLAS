import Init

namespace WBLangV12_7_T43_T47

def posPart (x : Int) : Int := if 0 ≤ x then x else 0

def negPart (x : Int) : Int := if x < 0 then -x else 0

private theorem posNegSpec (x : Int) :
    x = posPart x - negPart x ∧ 0 ≤ posPart x ∧ 0 ≤ negPart x := by
  unfold posPart negPart
  by_cases h : 0 ≤ x
  · have hn : ¬ x < 0 := by omega
    simp [*] <;> omega
  · have hn : x < 0 := by omega
    simp [*] <;> omega

theorem T43_swiglu_four_quadrant_exact_identity (g u : Int) :
    (g = posPart g - negPart g ∧ 0 ≤ posPart g ∧ 0 ≤ negPart g) ∧
    g * u =
      posPart g * posPart u - posPart g * negPart u
        - negPart g * posPart u + negPart g * negPart u := by
  have hg := posNegSpec g
  have hu := posNegSpec u
  refine ⟨hg, ?_⟩
  calc
    g * u = (posPart g - negPart g) * u :=
      congrArg (fun a : Int => a * u) hg.1
    _ = (posPart g - negPart g) * (posPart u - negPart u) :=
      congrArg (fun b : Int => (posPart g - negPart g) * b) hu.1
    _ = _ := by
      simp only [Int.sub_mul, Int.mul_sub] <;> omega

def dotI : List Int → List Int → Int
  | a :: vs, b :: xs => a * b + dotI vs xs
  | _, _ => 0

def vecScale (s : Int) : List Int → List Int
  | [] => []
  | a :: xs => (s * a) :: vecScale s xs

-- Coordinatewise addition, with missing coordinates treated as zero.
def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

private theorem vecAddZero (w u : List Int) (hLen : w.length = u.length) :
    vecAdd w (vecScale 0 u) = w := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons b us => simp at hLen
  | cons a ws ih =>
    cases u with
    | nil => rfl
    | cons b us =>
      have hTail : ws.length = us.length := Nat.succ.inj hLen
      change (a + 0 * b) :: vecAdd ws (vecScale 0 us) = a :: ws
      rw [Int.zero_mul, Int.add_zero, ih us hTail]

theorem T44_track_b5_rank1_nullspace_bystander_invariance
    (W_x W_xt u v x x_t : List Int) (alpha : Int)
    (hLen : W_x.length = u.length)
    (hNull : dotI v x = 0) (hTarget : dotI v x_t = alpha) :
    vecAdd W_x (vecScale (dotI v x) u) = W_x ∧
    vecAdd W_xt (vecScale (dotI v x_t) u) =
      vecAdd W_xt (vecScale alpha u) := by
  constructor
  · rw [hNull]
    exact vecAddZero W_x u hLen
  · rw [hTarget]

def isGuard105 (l : Nat) : Bool :=
  l == 0 || l == 1 || l == 34 || l == 38

-- This operation-specific flag is separate from layer-wide exclusion.
def isL11HcNorm (l : Nat) (hcNorm : Bool) : Bool :=
  (l == 11) && hcNorm

def filterSafeLayers (ls : List Nat) : List Nat :=
  ls.filter (fun l => Bool.not (isGuard105 l))

theorem T45_guard105_singularity_exclusion_soundness
    (ls : List Nat) (l : Nat) (h : l ∈ filterSafeLayers ls) :
    l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 34 ∧ l ≠ 38 := by
  unfold filterSafeLayers at h
  have hs : Bool.not (isGuard105 l) = true := (List.mem_filter.mp h).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> subst l <;> simp [isGuard105] at hs

def wilsonNum (k _n z2 : Nat) : Nat := 2 * k + z2

theorem T46_wilson_center_order_preservation
    (n z2 k1 k2 : Nat) (h12 : k1 ≤ k2) (h2n : k2 ≤ n) :
    wilsonNum k1 n z2 ≤ wilsonNum k2 n z2 ∧
    wilsonNum k1 n z2 ≤ 2 * (n + z2) := by
  unfold wilsonNum
  constructor <;> omega

def auroc2 (pos neg : List Int) : Nat :=
  (pos.map (fun p =>
    (neg.map (fun q => if q < p then 2 else if q == p then 1 else 0)).sum)).sum

private theorem tiedRow (c : Int) (n : Nat) :
    ((List.replicate n c).map (fun q =>
      if q < c then (2 : Nat) else if q == c then 1 else 0)).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
    have hc : ¬ c < c := by omega
    simp [*] <;> omega

-- With both classes nonempty, this count over 2 * m * n is exactly one half.
theorem T47_balanced_constant_score_exact_half_auroc (c : Int) (m n : Nat) :
    auroc2 (List.replicate m c) (List.replicate n c) = m * n := by
  induction m with
  | zero => simp [auroc2]
  | succ m ih =>
    unfold auroc2 at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.sum_cons, tiedRow, ih,
      Nat.succ_mul] <;> omega

#print axioms T43_swiglu_four_quadrant_exact_identity
#print axioms T44_track_b5_rank1_nullspace_bystander_invariance
#print axioms T45_guard105_singularity_exclusion_soundness
#print axioms T46_wilson_center_order_preservation
#print axioms T47_balanced_constant_score_exact_half_auroc

end WBLangV12_7_T43_T47
