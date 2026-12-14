import Init

namespace Round11

-- eBase and uBase are baseline successes in the observed-exposure and
-- unobserved-exposure strata. eTreat is the observed treated success count.
-- u encodes every possible missing treated success count.
theorem T91_exposure_missing_effect_sharp
    (eBase uBase eTreat uN : Nat) (effect : Int) :
    (∃ u : Nat, u ≤ uN ∧
      effect = (eTreat : Int) + (u : Int) - (eBase : Int) - (uBase : Int)) ↔
    (eTreat : Int) - (eBase : Int) - (uBase : Int) ≤ effect ∧
      effect ≤ (eTreat : Int) + (uN : Int) - (eBase : Int) - (uBase : Int) := by
  constructor
  · intro ⟨u,hu,h⟩
    omega
  · intro ⟨hl,hh⟩
    let v : Int := effect - (eTreat : Int) + (eBase : Int) + (uBase : Int)
    have hv : 0 ≤ v := by omega
    refine ⟨v.toNat,?_,?_⟩ <;> omega

-- A fresh record must satisfy the same semantic actuation test as a
-- checkpoint record. Identity and cached status alone are insufficient.
def ActiveGuard (requested : Bool) (eligible promoted : Nat) : Bool :=
  not requested || decide (eligible = 0 ∨ promoted > 0)

def OldAccept (identity cached requested : Bool) (eligible promoted : Nat) : Bool :=
  identity && (cached || ActiveGuard requested eligible promoted)

def NewAccept (identity requested : Bool) (eligible promoted : Nat) : Bool :=
  identity && ActiveGuard requested eligible promoted

theorem T92_resume_semantic_guard_exact
    (identity cached requested : Bool) (eligible promoted : Nat) :
    (NewAccept identity requested eligible promoted = true ↔
      identity = true ∧ (requested = false ∨ eligible = 0 ∨ promoted > 0)) ∧
    (NewAccept identity requested eligible promoted = true →
      OldAccept identity cached requested eligible promoted = true) ∧
    (OldAccept true true true 1 0 = true ∧
      NewAccept true true 1 0 = false) := by
  cases identity <;> cases cached <;> cases requested <;>
    simp [OldAccept,NewAccept,ActiveGuard]

-- Aggregate count P over m distinct positive-occupancy slots with
-- an independently established per-slot cap C.
def Occupied (C m P : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = m ∧
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ C) ∧ xs.sum = P

theorem T93_positive_slot_occupancy_exact (C m P : Nat) (hc : 1 ≤ C) :
    Occupied C m P ↔ m ≤ P ∧ P ≤ m*C := by
  induction m generalizing P with
  | zero =>
    constructor
    · intro ⟨xs,hl,_,hs⟩
      have hz : xs = [] := List.length_eq_zero_iff.mp hl
      simp [hz] at hs
      subst P
      simp
    · intro h
      have hp : P = 0 := by simp at h; omega
      subst P
      exact ⟨[],rfl,by simp,rfl⟩
  | succ m ih =>
    constructor
    · intro ⟨xs,hl,hb,hs⟩
      cases xs with
      | nil => simp at hl
      | cons x tail =>
        have hm : tail.length = m := by simpa using hl
        have hx := hb x (by simp)
        have ht : ∀ y ∈ tail, 1 ≤ y ∧ y ≤ C := by
          intro y hy
          exact hb y (by simp [hy])
        have htail := (ih tail.sum).mp ⟨tail,hm,ht,rfl⟩
        simp only [List.sum_cons] at hs
        rw [Nat.succ_mul]
        omega
    · intro ⟨hlo,hhi⟩
      let x := min C (P-m)
      have hx : 1 ≤ x ∧ x ≤ C := by
        unfold x
        omega
      have hmul : m ≤ m*C := by
        simpa using Nat.mul_le_mul_left m hc
      have hrem : m ≤ P-x ∧ P-x ≤ m*C := by
        rw [Nat.succ_mul] at hhi
        unfold x
        omega
      obtain ⟨tail,hl,hb,hs⟩ := (ih (P-x)).mpr hrem
      refine ⟨x::tail,by simp [hl],?_,?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with h|h
        · subst y
          exact hx
        · exact hb y h
      · simp only [List.sum_cons,hs]
        have hxp : x ≤ P := by unfold x; omega
        omega

end Round11

#print axioms Round11.T91_exposure_missing_effect_sharp
#print axioms Round11.T92_resume_semantic_guard_exact
#print axioms Round11.T93_positive_slot_occupancy_exact
