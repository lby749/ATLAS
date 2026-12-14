import Init

namespace WBLangV128

def clockMass : List Int → Int
  | [] => 0
  | x :: xs => x + clockMass xs

def clockCoupling (bias : Int) : List Int → Int
  | [] => 0
  | x :: xs => bias * x + clockCoupling bias xs

theorem T67_static_bias_zero_clock_coupling
    (bias : Int) (weights : List Int)
    (hzero : clockMass weights = 0) :
    clockCoupling bias weights = 0 := by
  have factor : ∀ xs : List Int,
      clockCoupling bias xs = bias * clockMass xs := by
    intro xs
    induction xs with
    | nil =>
      simp only [clockCoupling, clockMass, Int.mul_zero]
    | cons x xs ih =>
      change bias * x + clockCoupling bias xs =
        bias * (x + clockMass xs)
      rw [ih, Int.mul_add]
  rw [factor weights, hzero, Int.mul_zero]

theorem T68_three_regime_accuracy_decomposition
    (total closed parsed correct : Nat)
    (hc : closed ≤ total)
    (hp : parsed ≤ closed)
    (ha : correct ≤ parsed) :
    total = (total - closed) +
      ((closed - parsed) + ((parsed - correct) + correct)) := by
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hp, Nat.sub_add_cancel hc]

theorem T69_speculative_speedup_roofline_bound
    (committed window ticks serial gddr pcie compute : Nat)
    (ha : committed ≤ window + 1)
    (ht : serial + max gddr (max pcie compute) ≤ ticks) :
    committed * (serial + max gddr (max pcie compute)) ≤
      (window + 1) * ticks := by
  exact Nat.mul_le_mul ha ht

theorem T70_subadditive_interaction_envelope
    (gain0 gain1 loss0 loss1 u v : Nat)
    (hg : gain1 ≤ gain0)
    (hl : loss0 ≤ loss1)
    (hu : gain0 ≤ gain1 + u)
    (hv : loss1 ≤ loss0 + v) :
    gain1 + loss0 ≤ gain0 + loss1 ∧
    gain0 + loss1 ≤ (gain1 + loss0) + (u + v) := by
  constructor
  · exact Nat.add_le_add hg hl
  · calc
      gain0 + loss1 ≤ (gain1 + u) + (loss0 + v) :=
        Nat.add_le_add hu hv
      _ = (gain1 + loss0) + (u + v) := by
        simp only [Nat.add_left_comm, Nat.add_comm]

end WBLangV128

#print axioms WBLangV128.T67_static_bias_zero_clock_coupling
#print axioms WBLangV128.T68_three_regime_accuracy_decomposition
#print axioms WBLangV128.T69_speculative_speedup_roofline_bound
#print axioms WBLangV128.T70_subadditive_interaction_envelope
