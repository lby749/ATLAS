import Init

namespace Wave10

def pref : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: xs, n + 1 => a + pref xs n

def critical : List Nat → Nat → Nat
  | [], 0 => 0
  | [], _ + 1 => 1
  | _ :: _, 0 => 0
  | a :: xs, d + 1 => (critical xs (d + 1 - a)).succ

theorem T97_critical_depth_prefix_iff (xs : List Nat) (d n : Nat) (hn : n ≤ xs.length) :
    critical xs d ≤ n ↔ d ≤ pref xs n := by
  induction xs generalizing d n with
  | nil =>
    change n ≤ 0 at hn
    have hz : n = 0 := by omega
    subst n
    cases d <;> simp [critical, pref]
  | cons a xs ih =>
    cases n with
    | zero =>
      cases d <;> simp [critical, pref]
    | succ n =>
      have hs : n ≤ xs.length := Nat.le_of_succ_le_succ hn
      cases d with
      | zero => simp [critical]
      | succ d =>
        have hr : critical xs (d + 1 - a) ≤ n ↔
            d + 1 - a ≤ pref xs n := ih _ _ hs
        change (critical xs (d + 1 - a)).succ ≤ n.succ ↔
          d.succ ≤ a + pref xs n
        constructor
        · intro h
          have hb := hr.mp (Nat.le_of_succ_le_succ h)
          omega
        · intro h
          apply Nat.succ_le_succ
          apply hr.mpr
          omega

theorem T97b_cap_possible_iff (cap k d : Nat) :
    (∃ e : Nat, e ≤ cap ∧ d ≤ e * k) ↔ d ≤ cap * k := by
  constructor
  · intro h
    obtain ⟨e, he, hd⟩ := h
    exact Nat.le_trans hd (Nat.mul_le_mul_right k he)
  · intro hd
    exact ⟨cap, Nat.le_refl cap, hd⟩

def unkey (q r : Nat) : Nat → Nat
  | 0 => q
  | _ + 1 => r

def gate : Bool → Nat → Nat → Nat → Nat → Nat
  | false, q, r, _, t => unkey q r t
  | true, q, r, T, t => if t < T then q else unkey q r t

theorem T98_unlatched_trapping_vs_decode_latch_cap (e cap q r T t mass L g d : Nat)
    (hc : e ≤ cap) (hr : r ≤ q) (ht : t < T)
    (hg : mass ≤ L * g) (hd : q * e * (L * g) < d) :
    gate false q r T t * e * mass < d ∧
    gate false q r T (t + 1) = r ∧
    gate true q r T t = q ∧
    gate true q r T t * e ≤ q * cap := by
  have hk : gate false q r T t ≤ q := by
    cases t with
    | zero => exact Nat.le_refl q
    | succ _ => exact hr
  have he : gate false q r T t * e ≤ q * e :=
    Nat.mul_le_mul_right e hk
  have hm : gate false q r T t * e * mass ≤ q * e * (L * g) :=
    Nat.le_trans (Nat.mul_le_mul_right mass he)
      (Nat.mul_le_mul_left (q * e) hg)
  have hl : gate true q r T t = q := by simp [gate, ht]
  refine ⟨Nat.lt_of_le_of_lt hm hd, rfl, hl, ?_⟩
  rw [hl]
  exact Nat.mul_le_mul_left q hc

private def benignLoad (n e : Nat) : Nat :=
  (if 0 < n then e else 0) + (if 35 < n then e else 0)

theorem T98b_feasible_depth_window_counterexample (n : Nat) :
    (14 * 80 ≤ n * 80 ∧ benignLoad n 80 ≤ 85) ↔
    (14 ≤ n ∧ n ≤ 35) := by
  unfold benignLoad
  split <;> split <;> omega

def Band (m : Nat → Nat) (c T d : Nat) : Prop :=
  ∀ t : Nat, c ≤ t → t < c + T → d ≤ m (t - c)

theorem T99_dual_horizon_reserve_and_band_iff (need reserve B T d : Nat) (m : Nat → Nat) :
    (∃ c : Nat, need ≤ c ∧ c + reserve ≤ B ∧ Band m c T d) ↔
    (need + reserve ≤ B ∧ ∀ u : Nat, u < T → d ≤ m u) := by
  constructor
  · intro h
    obtain ⟨c, hc, hb, hm⟩ := h
    constructor
    · omega
    · intro u hu
      have hs : c ≤ c + u := by omega
      have he : c + u < c + T := by omega
      have hd := hm (c + u) hs he
      have hsub : c + u - c = u := by omega
      rw [hsub] at hd
      exact hd
  · intro h
    obtain ⟨hb, hm⟩ := h
    refine ⟨need, Nat.le_refl need, hb, ?_⟩
    intro t ht he
    apply hm (t - need)
    omega

end Wave10

#print axioms Wave10.T97_critical_depth_prefix_iff
#print axioms Wave10.T97b_cap_possible_iff
#print axioms Wave10.T98_unlatched_trapping_vs_decode_latch_cap
#print axioms Wave10.T98b_feasible_depth_window_counterexample
#print axioms Wave10.T99_dual_horizon_reserve_and_band_iff
