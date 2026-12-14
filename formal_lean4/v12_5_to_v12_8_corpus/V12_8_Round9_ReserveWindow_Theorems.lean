import Init

namespace Round9

-- A scalar VM observation j may first affect generated output y[j+2].
-- The closing count is therefore j+3 plus the response latency.
def SafeStep (B T O lag j : Nat) : Prop :=
  T ≤ j+3 ∧ j+3+lag+O ≤ B

theorem T85_latency_aware_reserve_window_iff
    (B T O lag j : Nat) :
    (SafeStep B T O lag j ↔
      O+lag+3 ≤ B ∧ T-3 ≤ j ∧ j ≤ B-(O+lag+3)) ∧
    ((∃ k, SafeStep B T O lag k) ↔ max T 3+lag+O ≤ B) ∧
    (SafeStep B T O lag j →
      ∀ need length delay, need ≤ T → length ≤ O → delay ≤ lag →
        need ≤ j+3+delay ∧ j+3+delay+length ≤ B) ∧
    (SafeStep B T O lag j → j+2 < B) := by
  constructor
  · unfold SafeStep
    omega
  · constructor
    · constructor
      · intro ⟨k,h⟩
        unfold SafeStep at h
        omega
      · intro h
        refine ⟨T-3,?_⟩
        unfold SafeStep
        omega
    · constructor
      · intro h need length delay hn hl hd
        unfold SafeStep at h
        omega
      · intro h
        unfold SafeStep at h
        omega

def Fits (B t T O : Nat) : Prop := T ≤ t ∧ t+O ≤ B

-- If a deterministic readout assigns the same value to two inputs,
-- their chosen close must belong to the intersection of feasible intervals.
theorem T86_aliased_readout_common_horizon_iff
    (B T1 O1 T2 O2 z1 z2 : Nat) (clock : Nat → Nat) :
    ((∃ t, Fits B t T1 O1 ∧ Fits B t T2 O2) ↔
      max T1 T2+max O1 O2 ≤ B) ∧
    (T1+O1 ≤ B → T2+O2 ≤ B → max T1 T2+max O1 O2 > B →
      (∃ t, Fits B t T1 O1) ∧ (∃ t, Fits B t T2 O2) ∧
        ¬ ∃ t, Fits B t T1 O1 ∧ Fits B t T2 O2) ∧
    (z1=z2 → max T1 T2+max O1 O2 > B →
      ¬ (Fits B (clock z1) T1 O1 ∧ Fits B (clock z2) T2 O2)) ∧
    (Fits 6144 4500 4500 1000 ∧ Fits 6144 1500 1500 4000 ∧
      ¬ ∃ t, Fits 6144 t 4500 1000 ∧ Fits 6144 t 1500 4000) := by
  have common :
      (∃ t, Fits B t T1 O1 ∧ Fits B t T2 O2) ↔
        max T1 T2+max O1 O2 ≤ B := by
    constructor
    · intro ⟨t,h1,h2⟩
      unfold Fits at h1 h2
      omega
    · intro h
      refine ⟨max T1 T2,?_,?_⟩ <;> unfold Fits <;> omega
  constructor
  · exact common
  · constructor
    · intro ha hb hbad
      constructor
      · exact ⟨T1,Nat.le_refl T1,ha⟩
      · constructor
        · exact ⟨T2,Nat.le_refl T2,hb⟩
        · intro h
          have hle := common.1 h
          omega
    · constructor
      · intro he hbad h
        rw [he] at h
        have hle := common.1 ⟨clock z2,h⟩
        omega
      · constructor
        · unfold Fits
          omega
        · constructor
          · unfold Fits
            omega
          · intro ⟨t,h1,h2⟩
            unfold Fits at h1 h2
            omega

-- Split-conformal finite rank thresholds for 90 and 95 percent coverage.
-- Exchangeability is a separate probabilistic premise, not inferred here.
def Rank90 (n : Nat) : Nat := (9*(n+1)+9)/10
def Rank95 (n : Nat) : Nat := (19*(n+1)+19)/20

theorem T87_finite_calibration_resolution (n : Nat) :
    (Rank90 n ≤ n ↔ 9 ≤ n) ∧
    (Rank95 n ≤ n ↔ 19 ≤ n) ∧
    9*(n+1) ≤ 10*Rank90 n ∧
    19*(n+1) ≤ 20*Rank95 n ∧
    (∀ k, k < Rank90 n → 10*k < 9*(n+1)) ∧
    (∀ k, k < Rank95 n → 20*k < 19*(n+1)) := by
  unfold Rank90 Rank95
  constructor
  · omega
  · constructor
    · omega
    · constructor
      · omega
      · constructor
        · omega
        · constructor <;> intro k h <;> omega

end Round9

#print axioms Round9.T85_latency_aware_reserve_window_iff
#print axioms Round9.T86_aliased_readout_common_horizon_iff
#print axioms Round9.T87_finite_calibration_resolution
