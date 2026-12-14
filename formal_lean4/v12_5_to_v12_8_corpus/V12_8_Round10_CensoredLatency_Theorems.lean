import Init

namespace Round10

-- In sorted extended-real scores the finite values form an initial block.
-- Only the finite-versus-infinite rank is modeled, not their magnitudes.
def FiniteAt (n finite k : Nat) : Bool :=
  decide (0 < k ∧ k ≤ n ∧ k ≤ finite)

theorem T88_failure_aware_finite_quantile_iff (n finite k : Nat)
    (hf : finite ≤ n) :
    (FiniteAt n finite k = true ↔ 0 < k ∧ k ≤ finite) ∧
    (finite < k → FiniteAt n finite k = false) ∧
    FiniteAt 100 91 91 = true ∧
    FiniteAt 100 57 91 = false ∧
    FiniteAt 100 57 96 = false ∧
    FiniteAt 79 70 72 = false := by
  constructor
  · simp [FiniteAt]
    omega
  · constructor
    · intro h
      have hbad : ¬ (0 < k ∧ k ≤ n ∧ k ≤ finite) := by omega
      simp [FiniteAt,hbad]
    · decide

-- No closing event by a censoring time gives a lower bound on possible
-- response delay; it yields no finite upper bound.
theorem T89_right_censor_no_finite_latency_upper (cut U : Nat) :
    (∃ delay, cut < delay ∧ U < delay) ∧
    (¬ ∀ delay, cut < delay → delay ≤ U) ∧
    (cut < U → cut+1 ≤ U) := by
  constructor
  · exact ⟨max cut U+1,by omega,by omega⟩
  · constructor
    · intro h
      have a : cut < max cut U+1 := by omega
      have b := h (max cut U+1) a
      omega
    · omega

-- A schedule is only constrained by its first permissible gate, one
-- pulse per VM step, and pulse positions preceding the closing output.
def Compatible (gate close k : Nat) (f : Nat → Nat) : Prop :=
  gate ≤ f 0 ∧
  (∀ i, i+1 < k → f i < f (i+1)) ∧
  (∀ i, i < k → f i+3 ≤ close)

theorem stride_lower (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i < f (i+1)) :
    f 0+n ≤ f n := by
  induction n with
  | zero => omega
  | succ n ih =>
      have a : ∀ i, i < n → f i < f (i+1) := by
        intro i hi
        exact h i (by omega)
      have b := ih a
      have c := h n (by omega)
      omega

theorem T90_count_only_latency_identification_interval
    (gate close k first : Nat) (hk : 0 < k) :
    ((∃ f : Nat → Nat, Compatible gate close k f ∧ f 0 = first) ↔
       gate ≤ first ∧ first+k+2 ≤ close) ∧
    (∀ f, Compatible gate close k f →
       k-1 ≤ close-(f 0+3) ∧ close-(f 0+3) ≤ close-(gate+3)) ∧
    (gate+k+2 ≤ close →
      (∃ f : Nat → Nat, Compatible gate close k f ∧ close-(f 0+3)=close-(gate+3)) ∧
      (∃ f : Nat → Nat, Compatible gate close k f ∧ close-(f 0+3)=k-1)) := by
  have necessary (f : Nat → Nat) (h : Compatible gate close k f) :
      f 0+k+2 ≤ close := by
    have hstep : ∀ i, i < k-1 → f i < f (i+1) := by
      intro i hi
      exact h.2.1 i (by omega)
    have hs := stride_lower f (k-1) hstep
    have hl := h.2.2 (k-1) (by omega)
    omega
  have construct (a : Nat) (ha : gate ≤ a) (hb : a+k+2 ≤ close) :
      Compatible gate close k (fun i => a+i) := by
    constructor
    · simp
      exact ha
    · constructor
      · intro i _hi
        change a+i < a+(i+1)
        omega
      · intro i hi
        change a+i+3 ≤ close
        omega
  constructor
  · constructor
    · intro ⟨f,h,hf⟩
      have hn := necessary f h
      have hg := h.1
      exact ⟨by omega,by omega⟩
    · intro h
      refine ⟨fun i => first+i,construct first h.1 h.2,?_⟩
      simp
  · constructor
    · intro f h
      have hn := necessary f h
      have hg := h.1
      omega
    · intro h
      constructor
      · refine ⟨fun i => gate+i,construct gate (Nat.le_refl _) h,?_⟩
        simp
      · let a := close-(k+2)
        have ha : gate ≤ a := by unfold a; omega
        have hb : a+k+2 ≤ close := by unfold a; omega
        refine ⟨fun i => a+i,construct a ha hb,?_⟩
        change close-(a+0+3)=k-1
        unfold a
        omega

end Round10

#print axioms Round10.T88_failure_aware_finite_quantile_iff
#print axioms Round10.T89_right_censor_no_finite_latency_upper
#print axioms Round10.T90_count_only_latency_identification_interval
