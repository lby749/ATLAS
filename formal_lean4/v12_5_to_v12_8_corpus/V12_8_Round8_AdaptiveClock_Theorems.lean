import Init

namespace Round8

-- All lengths count generated tokens, including the closing marker.
def ThinkBudget (B floor reserve : Nat) : Nat := max floor (B-reserve)
def Fit (B close need length : Nat) : Prop :=
  need ≤ close ∧ close+length ≤ B

theorem T83_two_phase_output_reserve_completion_iff
    (B floor close need length reserve : Nat) :
    (Fit B close need length ↔ need ≤ close ∧ close ≤ B ∧ length ≤ B-close) ∧
    ((∃ t, Fit B t need length) ↔ need+length ≤ B) ∧
    (B*76/100 ≤ close → B-B*76/100 < length → ¬ Fit B close need length) ∧
    (floor+reserve ≤ B → length ≤ reserve → need ≤ ThinkBudget B floor reserve →
      Fit B (ThinkBudget B floor reserve) need length) ∧
    (floor+reserve ≤ B → length ≤ reserve → need ≤ close →
      close ≤ ThinkBudget B floor reserve → Fit B close need length) ∧
    (floor+reserve ≤ B → B-reserve < need →
      ¬ ∃ t, need ≤ t ∧ t ≤ ThinkBudget B floor reserve) ∧
    (Fit 10 7 7 3 ∧ ¬ ∃ t, Fit 10 t 7 3 ∧ t ≤ ThinkBudget 10 1 5) := by
  have hH (hf : floor+reserve ≤ B) :
      ThinkBudget B floor reserve = B-reserve := by
    unfold ThinkBudget
    omega
  constructor
  · unfold Fit
    omega
  · constructor
    · constructor
      · rintro ⟨t,ht⟩
        unfold Fit at ht
        omega
      · intro h
        exact ⟨need,Nat.le_refl need,h⟩
    · constructor
      · intro hc hl hf
        unfold Fit at hf
        omega
      · constructor
        · intro hf hl hn
          rw [hH hf] at hn
          unfold Fit
          rw [hH hf]
          omega
        · constructor
          · intro hf hl hn hc
            rw [hH hf] at hc
            unfold Fit
            omega
          · constructor
            · intro hf hn ⟨t,ht,hc⟩
              rw [hH hf] at hc
              omega
            · constructor
              · unfold Fit
                omega
              · intro ⟨t,ht,hh⟩
                unfold Fit at ht
                unfold ThinkBudget at hh
                omega

-- The actual baseline uses round-to-nearest percentages. Short mode
-- preserves its exact clock, while the long branch uses the think budget.
def ClockBudget (B floor short reserve : Nat) : Nat :=
  if reserve ≤ short then B else ThinkBudget B floor reserve

def Gate1 (H : Nat) : Nat := (56*H+50)/100
def Gate2 (H : Nat) : Nat := (76*H+50)/100

def Pulse (B floor short reserve t gain : Nat) : Nat :=
  if t < Gate1 (ClockBudget B floor short reserve)+2 then 0 else gain

theorem clock_antitone (B floor short r1 r2 : Nat)
    (hf : floor ≤ B) (hr : r1 ≤ r2) :
    ClockBudget B floor short r2 ≤ ClockBudget B floor short r1 := by
  unfold ClockBudget ThinkBudget
  by_cases h1 : r1 ≤ short <;> by_cases h2 : r2 ≤ short <;>
    simp [h1,h2] <;> omega

theorem T84_adaptive_clock_monotone_preservation_and_short_equivalence
    (B floor short r1 r2 close fast t gain cap : Nat)
    (hf : floor ≤ B) (hr : r1 ≤ r2) (hg : gain ≤ cap) :
    ThinkBudget B floor r2 ≤ ThinkBudget B floor r1 ∧
    Gate1 (ClockBudget B floor short r2) ≤ Gate1 (ClockBudget B floor short r1) ∧
    Gate2 (ClockBudget B floor short r2) ≤ Gate2 (ClockBudget B floor short r1) ∧
    (r1 ≤ short → Gate1 (ClockBudget B floor short r1) = Gate1 B ∧
      Gate2 (ClockBudget B floor short r1) = Gate2 B) ∧
    (fast < Gate1 (ClockBudget B floor short r2)+2 → t ≤ fast →
      Pulse B floor short r2 t gain = 0) ∧
    Pulse B floor short r2 t gain ≤ cap ∧
    (floor+r2 ≤ B → close ≤ ThinkBudget B floor r2 → r2 ≤ B-close) := by
  have hclock := clock_antitone B floor short r1 r2 hf hr
  constructor
  · unfold ThinkBudget
    omega
  · constructor
    · unfold Gate1
      omega
    · constructor
      · unfold Gate2
        omega
      · constructor
        · intro hs
          simp [ClockBudget,hs]
        · constructor
          · intro hfast ht
            have he : t < Gate1 (ClockBudget B floor short r2)+2 := by omega
            simp [Pulse,he]
          · constructor
            · unfold Pulse
              split <;> omega
            · intro hf2 hc
              unfold ThinkBudget at hc
              omega

end Round8

#print axioms Round8.T83_two_phase_output_reserve_completion_iff
#print axioms Round8.T84_adaptive_clock_monotone_preservation_and_short_equivalence
