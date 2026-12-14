import Init

namespace WBLangV12_7_T48_T53

abbrev SizedList (α : Type) (n : Nat) :=
  { xs : List α // xs.length = n }

abbrev CycleGuard (K repCount : Nat) : Prop :=
  K ≤ repCount

-- None is a halted tick. Some true is an executed repeated step.
def cycleAction (K repCount : Nat) (repeated : Bool) : Option Bool :=
  if CycleGuard K repCount then none else some repeated

def repeatIncrement : Option Bool → Nat
  | some true => 1
  | _ => 0

-- The pair records the final repetition count and the number of
-- repeated steps executed with the guard already active on entry.
def cycleTrace (K : Nat) : Nat → List Bool → Nat × Nat
  | c, [] => (c, 0)
  | c, b :: bs =>
    let inc := repeatIncrement (cycleAction K c b)
    let result := cycleTrace K (c + inc) bs
    (result.1, (if CycleGuard K c then inc else 0) + result.2)

private theorem cycleTrace_bounds (K : Nat) (trace : List Bool) :
    ∀ c : Nat, c ≤ K →
      (cycleTrace K c trace).2 = 0 ∧ (cycleTrace K c trace).1 ≤ K := by
  induction trace with
  | nil =>
    intro c hc
    exact ⟨rfl, hc⟩
  | cons b bs ih =>
    intro c hc
    by_cases h : CycleGuard K c
    · simp [cycleTrace, cycleAction, repeatIncrement, h]
      exact ih c hc
    · cases b with
      | false =>
        simp [cycleTrace, cycleAction, repeatIncrement, h]
        exact ih c hc
      | true =>
        have hnext : c + 1 ≤ K := by
          change ¬ K ≤ c at h
          omega
        simp [cycleTrace, cycleAction, repeatIncrement, h]
        exact ih (c + 1) hnext

theorem T48_cycleguard_loop_suppression_bound
    (K T : Nat) (trace : SizedList Bool T) :
    (cycleTrace K 0 trace.val).2 = 0 ∧
    (cycleTrace K 0 trace.val).1 ≤ K :=
  cycleTrace_bounds K trace.val 0 (Nat.zero_le K)

def tau (tau0 slope L : Nat) : Nat :=
  tau0 + slope * L

theorem T49_cast_length_threshold_monotonicity (tau0 slope : Nat) :
    (∀ L1 L2 : Nat, L1 ≤ L2 → tau tau0 slope L1 ≤ tau tau0 slope L2) ∧
    (∀ score L dL : Nat,
      (score + slope * dL ≥ tau tau0 slope (L + dL)) ↔
        score ≥ tau tau0 slope L) := by
  constructor
  · intro L1 L2 h
    exact Nat.add_le_add_left (Nat.mul_le_mul_left slope h) tau0
  · intro score L dL
    simp only [tau, Nat.mul_add, ← Nat.add_assoc]
    omega

structure CompressionRound where
  cost : Nat
  anchor : Nat
  saved : Nat
  balance : anchor + saved = cost

theorem CompressionRound.anchor_le_cost (r : CompressionRound) :
    r.anchor ≤ r.cost := by
  have h := r.balance
  omega

def retained (rs : List CompressionRound) : Nat :=
  (rs.map CompressionRound.anchor).sum

def released (rs : List CompressionRound) : Nat :=
  (rs.map CompressionRound.saved).sum

def consumed (rs : List CompressionRound) : Nat :=
  (rs.map CompressionRound.cost).sum

private theorem compression_balance (rs : List CompressionRound) :
    retained rs + released rs = consumed rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := r.balance
    change (rs.map CompressionRound.anchor).sum +
      (rs.map CompressionRound.saved).sum =
        (rs.map CompressionRound.cost).sum at ih
    simp only [retained, released, consumed, List.map_cons, List.sum_cons]
    omega

theorem T50_arscp_error_anchored_budget_conservation
    (R : Nat) (rounds : SizedList CompressionRound R) :
    retained rounds.val ≤ consumed rounds.val ∧
    retained rounds.val + released rounds.val = consumed rounds.val := by
  have h := compression_balance rounds.val
  exact ⟨by omega, h⟩

def dotI : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + dotI xs ys

def vecScale (a : Int) (xs : List Int) : List Int :=
  xs.map (fun x => a * x)

-- Missing coordinates are treated as zero.
def vecSub : List Int → List Int → List Int
  | [], ys => ys.map (fun y => 0 - y)
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def projOrth (q v : List Int) : List Int :=
  vecSub (vecScale (dotI q q) v) (vecScale (dotI q v) q)

private theorem dotI_nil_right (q : List Int) : dotI q [] = 0 := by
  cases q <;> rfl

private theorem dotI_vecScale (a : Int) (q v : List Int) :
    dotI q (vecScale a v) = a * dotI q v := by
  induction q generalizing v with
  | nil => simp [dotI]
  | cons x q ih =>
    cases v with
    | nil => simp [vecScale, dotI]
    | cons y v =>
      change x * (a * y) + dotI q (vecScale a v) =
        a * (x * y + dotI q v)
      rw [ih v, Int.mul_add, ← Int.mul_assoc x a y,
        Int.mul_comm x a, Int.mul_assoc a x y]

private theorem dotI_vecSub (q u v : List Int) :
    dotI q (vecSub u v) = dotI q u - dotI q v := by
  induction q generalizing u v with
  | nil => simp [dotI]
  | cons a q ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [vecSub, dotI]
      | cons y v =>
        change a * (0 - y) + dotI q (vecSub [] v) =
          0 - (a * y + dotI q v)
        rw [ih [] v, Int.mul_sub, Int.mul_zero, dotI_nil_right]
        omega
    | cons x u =>
      cases v with
      | nil => simp [vecSub, dotI]
      | cons y v =>
        change a * (x - y) + dotI q (vecSub u v) =
          (a * x + dotI q u) - (a * y + dotI q v)
        rw [ih u v, Int.mul_sub]
        omega

private theorem vecScale_length (a : Int) (xs : List Int) :
    (vecScale a xs).length = xs.length := by
  simp [vecScale]

private theorem vecSub_length_right (u v : List Int) :
    v.length ≤ (vecSub u v).length := by
  induction v generalizing u with
  | nil => exact Nat.zero_le _
  | cons y v ih =>
    cases u with
    | nil => simp [vecSub]
    | cons x u =>
      change v.length + 1 ≤ (vecSub u v).length + 1
      exact Nat.succ_le_succ (ih u)

private theorem vecSub_zero_right (u q : List Int) (h : q.length ≤ u.length) :
    vecSub u (vecScale 0 q) = u := by
  induction q generalizing u with
  | nil => cases u <;> rfl
  | cons y q ih =>
    cases u with
    | nil =>
      change q.length + 1 ≤ 0 at h
      omega
    | cons x u =>
      have ht : q.length ≤ u.length := Nat.le_of_succ_le_succ h
      change (x - 0 * y) :: vecSub u (vecScale 0 q) = x :: u
      rw [Int.zero_mul, Int.sub_zero, ih u ht]

private theorem intSquare_pos (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have hn : 0 < -a := by omega
    have hp := Int.mul_pos hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

private theorem intSquare_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : a = 0
  · simp [h]
  · have hp := intSquare_pos a h
    omega

private theorem dotI_self_nonneg (q : List Int) : 0 ≤ dotI q q := by
  induction q with
  | nil => decide
  | cons a q ih =>
    change 0 ≤ a * a + dotI q q
    have ha := intSquare_nonneg a
    omega

-- The scale factor is positive for a nonzero direction, not for the zero vector.
theorem dotI_self_pos_of_nonzero_coordinate (q : List Int) :
    (∃ x ∈ q, x ≠ 0) → 0 < dotI q q := by
  induction q with
  | nil =>
    intro h
    obtain ⟨x, hx, _⟩ := h
    simp at hx
  | cons a q ih =>
    intro h
    obtain ⟨x, hx, hx0⟩ := h
    simp only [List.mem_cons] at hx
    change 0 < a * a + dotI q q
    rcases hx with he | hm
    · subst x
      have hp := intSquare_pos a hx0
      have hq := dotI_self_nonneg q
      omega
    · have hp := ih ⟨x, hm, hx0⟩
      have ha := intSquare_nonneg a
      omega

-- Zero extension gives both identities even without equal input lengths.
theorem T51_qr_gram_schmidt_residual_exact_orthogonality (q v : List Int) :
    dotI q (projOrth q v) = 0 ∧
    projOrth q (projOrth q v) = vecScale (dotI q q) (projOrth q v) := by
  have horth : dotI q (projOrth q v) = 0 := by
    unfold projOrth
    simp only [dotI_vecSub, dotI_vecScale]
    rw [Int.mul_comm (dotI q v) (dotI q q), Int.sub_self]
  refine ⟨horth, ?_⟩
  have hlen : q.length ≤ (projOrth q v).length := by
    have h := vecSub_length_right (vecScale (dotI q q) v) (vecScale (dotI q v) q)
    rw [vecScale_length] at h
    exact h
  have hs : q.length ≤ (vecScale (dotI q q) (projOrth q v)).length := by
    rw [vecScale_length]
    exact hlen
  change vecSub (vecScale (dotI q q) (projOrth q v))
    (vecScale (dotI q (projOrth q v)) q) = vecScale (dotI q q) (projOrth q v)
  rw [horth]
  exact vecSub_zero_right _ _ hs

def S1 (xs : List Nat) : Nat := xs.sum

def S2 (xs : List Nat) : Nat := (xs.map (fun x => x * x)).sum

private theorem S1_cons (x : Nat) (xs : List Nat) :
    S1 (x :: xs) = x + S1 xs := by
  simp only [S1, List.sum_cons]

private theorem S2_cons (x : Nat) (xs : List Nat) :
    S2 (x :: xs) = x * x + S2 xs := by
  simp only [S2, List.map_cons, List.sum_cons]

private theorem twice_mul_le_squares_ordered (x y : Nat) (h : x ≤ y) :
    2 * x * y ≤ x * x + y * y := by
  let d := y - x
  have hy : y = x + d := by
    change y = x + (y - x)
    omega
  rw [hy]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d x]
  omega

private theorem twice_mul_le_squares (x y : Nat) :
    2 * x * y ≤ x * x + y * y := by
  rcases Nat.le_total x y with h | h
  · exact twice_mul_le_squares_ordered x y h
  · simpa only [Nat.mul_assoc, Nat.mul_comm y x, Nat.add_comm (y * y) (x * x)]
      using twice_mul_le_squares_ordered y x h

private theorem sum_twice_mul_le_squares (x : Nat) (xs : List Nat) :
    2 * x * S1 xs ≤ xs.length * (x * x) + S2 xs := by
  induction xs with
  | nil => simp [S1, S2]
  | cons y xs ih =>
    have hy := twice_mul_le_squares x y
    rw [S1_cons, S2_cons]
    change 2 * x * (y + S1 xs) ≤
      (xs.length + 1) * (x * x) + (y * y + S2 xs)
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

-- The integer inequalities also hold when S2 is zero and the ratio is undefined.
theorem T52_participation_ratio_cauchy_schwarz_bounds (xs : List Nat) :
    S2 xs ≤ S1 xs * S1 xs ∧ S1 xs * S1 xs ≤ xs.length * S2 xs := by
  constructor
  · induction xs with
    | nil => decide
    | cons x xs ih =>
      simp only [S1_cons, S2_cons, Nat.mul_add, Nat.add_mul]
      omega
  · induction xs with
    | nil => decide
    | cons x xs ih =>
      have h := sum_twice_mul_le_squares x xs
      rw [Nat.mul_assoc 2 x (S1 xs)] at h
      rw [S1_cons, S2_cons]
      change (x + S1 xs) * (x + S1 xs) ≤
        (xs.length + 1) * (x * x + S2 xs)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_comm (S1 xs) x]
      omega

abbrev WBRegisters := Fin 20 → Nat

def clampNat (x hi : Nat) : Nat := min x hi

def wbStep (regs : WBRegisters) (counter : Fin 20) (x hi : Nat) : WBRegisters :=
  fun i => if i = counter then clampNat x hi else regs i

theorem T53_wbisa_vm_register_bounds_safety
    (regs : WBRegisters) (counter : Fin 20) (x hi : Nat) :
    clampNat x hi ≤ hi ∧
    clampNat (clampNat x hi) hi = clampNat x hi ∧
    (∀ y : Nat, x ≤ y → clampNat x hi ≤ clampNat y hi) ∧
    wbStep regs counter x hi counter ≤ hi ∧
    (∀ i : Fin 20, i ≠ counter → wbStep regs counter x hi i = regs i) := by
  have hb : clampNat x hi ≤ hi := Nat.min_le_right x hi
  have hf : clampNat (clampNat x hi) hi = clampNat x hi := Nat.min_eq_left hb
  refine ⟨hb, hf, ?_, ?_, ?_⟩
  · intro y hxy
    change min x hi ≤ min y hi
    by_cases hy : y ≤ hi
    · rw [Nat.min_eq_left hy]
      exact Nat.le_trans (Nat.min_le_left x hi) hxy
    · have hiy : hi ≤ y := by omega
      rw [Nat.min_eq_right hiy]
      exact hb
  · simpa [wbStep] using hb
  · intro i h
    simp [wbStep, h]

#print axioms T48_cycleguard_loop_suppression_bound
#print axioms T49_cast_length_threshold_monotonicity
#print axioms T50_arscp_error_anchored_budget_conservation
#print axioms T51_qr_gram_schmidt_residual_exact_orthogonality
#print axioms T52_participation_ratio_cauchy_schwarz_bounds
#print axioms T53_wbisa_vm_register_bounds_safety

end WBLangV12_7_T48_T53
