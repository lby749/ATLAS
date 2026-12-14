import Init

namespace WBLangV12_7_T38_T42

universe us ua

def iterate {α : Type us} (g : α → α) : Nat → α → α
  | 0, s => s
  | k + 1, s => g (iterate g k s)

def stepState (f : Int → Int → Int) (u : Nat → Int) (s0 : Int) :
    Nat → Int
  | 0 => s0
  | t + 1 => f (stepState f u s0 t) (u t)

def uTail (T0 : Nat) (u : Nat → Int) (t : Nat) : Int :=
  if t < T0 then u t else 0

theorem T38_zero_tail_horizon_zero_post_drive
    (f : Int → Int → Int) (u : Nat → Int) (s0 : Int) (T0 : Nat) :
    (∀ t : Nat, T0 ≤ t → uTail T0 u t = 0) ∧
    (∀ g : Int → Int, (∀ s : Int, f s 0 = g s) →
      ∀ k : Nat, stepState f (uTail T0 u) s0 (T0 + k) =
        iterate g k (stepState f (uTail T0 u) s0 T0)) := by
  have htail (t : Nat) (ht : T0 ≤ t) : uTail T0 u t = 0 := by
    have hnot : ¬ t < T0 := Nat.not_lt_of_ge ht
    simp [uTail, hnot]
  refine ⟨htail, ?_⟩
  intro g hzero k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : T0 ≤ T0 + k := by
      simpa only [Nat.add_zero] using
        (Nat.add_le_add (Nat.le_refl T0) (Nat.zero_le k))
    change
      f (stepState f (uTail T0 u) s0 (T0 + k)) (uTail T0 u (T0 + k)) =
        g (iterate g k (stepState f (uTail T0 u) s0 T0))
    rw [htail (T0 + k) hk, hzero, ih]

def ManskiCompletion (obs_pos miss miss_pos true_pos : Nat) : Prop :=
  miss_pos ≤ miss ∧ true_pos = obs_pos + miss_pos

-- The partition fixes the population size. The bounds use only the
-- observed positive count and the completion constraints.
theorem T39_manski_partial_identification_bounds
    (N obs_pos obs_neg miss miss_pos true_pos : Nat)
    (_hN : obs_pos + obs_neg + miss = N)
    (hcomp : ManskiCompletion obs_pos miss miss_pos true_pos) :
    (obs_pos ≤ true_pos ∧ true_pos ≤ obs_pos + miss) ∧
    ((obs_pos + miss) - obs_pos = miss) ∧
    ManskiCompletion obs_pos miss 0 obs_pos ∧
    ManskiCompletion obs_pos miss miss (obs_pos + miss) := by
  have hc : miss_pos ≤ miss ∧ true_pos = obs_pos + miss_pos := hcomp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc.2]
    constructor
    · simpa only [Nat.add_zero] using
        (Nat.add_le_add (Nat.le_refl obs_pos) (Nat.zero_le miss_pos))
    · exact Nat.add_le_add (Nat.le_refl obs_pos) hc.1
  · exact Nat.add_sub_cancel_left obs_pos miss
  · exact ⟨Nat.zero_le miss, (Nat.add_zero obs_pos).symm⟩
  · exact ⟨Nat.le_refl miss, rfl⟩

def runGen {State : Type us} {Action : Type ua}
    (step : State → Action → State) (ctrl : State → Action) (s0 : State) :
    Nat → State
  | 0 => s0
  | t + 1 =>
    let s := runGen step ctrl s0 t
    step s (ctrl s)

theorem T40_exactsync_noop_trajectory_equivalence
    {State : Type us} {Action : Type ua}
    (step : State → Action → State) (noop : Action)
    (baseStep : State → State) (s0 : State)
    (hnoop : ∀ s : State, step s noop = baseStep s) :
    ∀ t : Nat, runGen step (fun _ => noop) s0 t = iterate baseStep t s0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (runGen step (fun _ => noop) s0 t) noop =
      baseStep (iterate baseStep t s0)
    rw [hnoop, ih]

def polyCost (M dAct logK : Nat) : Nat :=
  M * (dAct + logK)

def expCost (H L : Nat) : Nat :=
  (H + 1) ^ L

theorem T41_wblang_polynomial_vs_exponential_complexity :
    (∀ M1 M2 dAct logK : Nat,
      polyCost (M1 + M2) dAct logK =
        polyCost M1 dAct logK + polyCost M2 dAct logK) ∧
    (∀ M dAct logK : Nat, M ≤ 64 → dAct ≤ 2048 → logK ≤ 32 →
      polyCost M dAct logK < expCost 4 40) := by
  constructor
  · intro M1 M2 dAct logK
    exact Nat.add_mul M1 M2 (dAct + logK)
  · intro M dAct logK hM hd hlog
    have hdim : dAct + logK ≤ 2080 := Nat.add_le_add hd hlog
    have hcost : polyCost M dAct logK ≤ 64 * 2080 :=
      Nat.mul_le_mul hM hdim
    have hpow : ∀ k : Nat, (5 : Nat) ^ 9 ≤ 5 ^ (9 + k) := by
      intro k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        rw [Nat.add_succ 9 k, Nat.pow_succ 5 (9 + k)]
        have hm : (5 : Nat) ^ (9 + k) * 1 ≤ 5 ^ (9 + k) * 5 :=
          Nat.mul_le_mul_left _ (by decide)
        exact Nat.le_trans ih (by simpa only [Nat.mul_one] using hm)
    calc
      polyCost M dAct logK ≤ 64 * 2080 := hcost
      _ < (5 : Nat) ^ 9 := by decide
      _ ≤ expCost 4 40 := hpow 31

-- Missing coordinates are zero. The dot product can skip an unmatched
-- tail, but subtraction must retain it to preserve orthogonality.
def dotI : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + dotI xs ys

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: vecScale c xs

def vecSub : List Int → List Int → List Int
  | [], ys => vecScale (-1) ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def projTan (h d : List Int) : List Int :=
  vecSub (vecScale (dotI h h) d) (vecScale (dotI h d) h)

private theorem vecScale_mul (a b : Int) (xs : List Int) :
    vecScale a (vecScale b xs) = vecScale (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [vecScale, ih, Int.mul_assoc]

private theorem vecScale_sub (c : Int) (xs ys : List Int) :
    vecScale c (vecSub xs ys) = vecSub (vecScale c xs) (vecScale c ys) := by
  induction xs generalizing ys with
  | nil =>
    simp only [vecScale, vecSub, vecScale_mul]
    rw [Int.mul_comm c (-1)]
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [vecScale, vecSub, ih, Int.mul_sub]

private theorem dotI_scale_left (c : Int) (xs ys : List Int) :
    dotI (vecScale c xs) ys = c * dotI xs ys := by
  induction xs generalizing ys with
  | nil => simp only [vecScale, dotI, Int.mul_zero]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [vecScale, dotI, Int.mul_zero]
    | cons y ys =>
      simp only [vecScale, dotI, ih, Int.mul_add, Int.mul_assoc]

private theorem dotI_scale_right (c : Int) (xs ys : List Int) :
    dotI xs (vecScale c ys) = c * dotI xs ys := by
  induction xs generalizing ys with
  | nil => simp only [dotI, Int.mul_zero]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [vecScale, dotI, Int.mul_zero]
    | cons y ys =>
      simp only [vecScale, dotI, ih, Int.mul_add]
      rw [← Int.mul_assoc x c y, Int.mul_comm x c, Int.mul_assoc c x y]

private theorem int_sub_add_sub (a b c d : Int) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  have hneg : -(b + d) = -b + -d := by
    calc
      -(b + d) = (-1 : Int) * (b + d) := by
        rw [Int.neg_mul, Int.one_mul]
      _ = (-1 : Int) * b + (-1 : Int) * d := Int.mul_add _ _ _
      _ = -b + -d := by simp only [Int.neg_mul, Int.one_mul]
  simp only [Int.sub_eq_add_neg, hneg]
  calc
    (a + -b) + (c + -d) = a + (-b + (c + -d)) := Int.add_assoc _ _ _
    _ = a + (c + (-b + -d)) := by
      rw [← Int.add_assoc (-b) c (-d), Int.add_comm (-b) c,
        Int.add_assoc c (-b) (-d)]
    _ = (a + c) + (-b + -d) := (Int.add_assoc _ _ _).symm

private theorem dotI_sub_right (h xs ys : List Int) :
    dotI h (vecSub xs ys) = dotI h xs - dotI h ys := by
  induction h generalizing xs ys with
  | nil => simp only [dotI, Int.sub_self]
  | cons z h ih =>
    cases xs with
    | nil =>
      simp only [vecSub, dotI, dotI_scale_right, Int.neg_mul,
        Int.one_mul, Int.zero_sub]
    | cons x xs =>
      cases ys with
      | nil => simp only [vecSub, dotI, Int.sub_zero]
      | cons y ys =>
        simp only [vecSub, dotI, ih, Int.mul_sub]
        exact int_sub_add_sub _ _ _ _

theorem T42_prermsnorm_tangent_projection_exact_orthogonality
    (h d : List Int) :
    dotI h (projTan h d) = 0 ∧
    (∀ c : Int, projTan (vecScale c h) d = vecScale (c * c) (projTan h d)) := by
  constructor
  · simp only [projTan, dotI_sub_right, dotI_scale_right]
    rw [Int.mul_comm (dotI h h) (dotI h d), Int.sub_self]
  · intro c
    have hhh : dotI (vecScale c h) (vecScale c h) = (c * c) * dotI h h := by
      rw [dotI_scale_left, dotI_scale_right, Int.mul_assoc]
    have hhd : dotI (vecScale c h) d = c * dotI h d :=
      dotI_scale_left c h d
    have hswap : (c * dotI h d) * c = (c * c) * dotI h d := by
      rw [Int.mul_assoc c (dotI h d) c, Int.mul_comm (dotI h d) c,
        ← Int.mul_assoc c c (dotI h d)]
    unfold projTan
    rw [hhh, hhd, vecScale_mul (c * dotI h d) c h, hswap,
      vecScale_sub (c * c), vecScale_mul (c * c) (dotI h h) d,
      vecScale_mul (c * c) (dotI h d) h]

#print axioms T38_zero_tail_horizon_zero_post_drive
#print axioms T39_manski_partial_identification_bounds
#print axioms T40_exactsync_noop_trajectory_equivalence
#print axioms T41_wblang_polynomial_vs_exponential_complexity
#print axioms T42_prermsnorm_tangent_projection_exact_orthogonality

end WBLangV12_7_T38_T42
