import Init

namespace Round7

-- Exact fixed-point margin contracts, with ties non-dominant.
def Robust (margin gain radius : Int) : Prop :=
  ∀ drift : Int, -radius ≤ drift → drift ≤ radius → 0 < margin - gain * drift

theorem robust_iff (margin gain radius : Int)
    (hg : 0 ≤ gain) (hr : 0 ≤ radius) :
    Robust margin gain radius ↔ gain * radius < margin := by
  constructor
  · intro h
    have h0 : -radius ≤ radius := by omega
    have h1 := h radius h0 (Int.le_refl radius)
    omega
  · intro h drift _hi hj
    have hc := Int.mul_le_mul_of_nonneg_left hj hg
    omega

def RobustBox (margin g1 g2 r1 r2 : Int) : Prop :=
  ∀ x y : Int, -r1 ≤ x → x ≤ r1 → -r2 ≤ y → y ≤ r2 →
    0 < margin - g1*x - g2*y

theorem robust_box_iff (margin g1 g2 r1 r2 : Int)
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    RobustBox margin g1 g2 r1 r2 ↔ g1*r1 + g2*r2 < margin := by
  constructor
  · intro h
    have h1 : -r1 ≤ r1 := by omega
    have h2 : -r2 ≤ r2 := by omega
    have z := h r1 r2 h1 (Int.le_refl r1) h2 (Int.le_refl r2)
    omega
  · intro h x y _hx hx2 _hy hy2
    have hx := Int.mul_le_mul_of_nonneg_left hx2 hg1
    have hy := Int.mul_le_mul_of_nonneg_left hy2 hg2
    omega

-- M is the retained first-stage margin, V a positive projected second
-- contribution. scale is the denominator of the fixed-point contraction.
-- Equal per-stage norm budgets are a premise of the outer vector model.
theorem margin_radius_contract (M V scale retention D : Int)
    (hM : 0 ≤ M) (hV : 0 < V) (hs : 0 < scale)
    (hr : 0 ≤ retention ∧ retention ≤ scale) (hD : 0 ≤ D) :
    (Robust M 1 D ↔ D < M) ∧
    (Robust (scale*(M+V)) retention D ↔ retention*D < scale*(M+V)) ∧
    (∀ d, 0 ≤ d → Robust M 1 d → Robust (scale*(M+V)) retention d) ∧
    (¬ Robust M 1 M ∧ Robust (scale*(M+V)) retention M) ∧
    (∀ free, 0 ≤ free →
      (RobustBox (scale*(M+V)) retention scale D free ↔
       retention*D + scale*free < scale*(M+V))) ∧
    ¬ RobustBox (scale*(M+V)) retention scale 0 (M+V) := by
  have hs0 : 0 ≤ scale := by omega
  have unit_nonneg : (0 : Int) ≤ 1 := by decide
  have extend (d : Int) (hd : 0 ≤ d) (hdM : d ≤ M) :
      Robust (scale*(M+V)) retention d := by
    apply (robust_iff _ _ _ hr.1 hd).2
    have h1 := Int.mul_le_mul_of_nonneg_right hr.2 hd
    have h2 := Int.mul_le_mul_of_nonneg_left hdM hs0
    have hmv : M < M+V := by omega
    have h3 := Int.mul_lt_mul_of_pos_left hmv hs
    omega
  constructor
  · simpa using robust_iff M 1 D unit_nonneg hD
  · constructor
    · exact robust_iff _ _ _ hr.1 hD
    · constructor
      · intro d hd h
        have hlt : d < M := by
          simpa using (robust_iff M 1 d unit_nonneg hd).1 h
        exact extend d hd (Int.le_of_lt hlt)
      · constructor
        · constructor
          · intro h
            have z : M < M := by
              simpa using (robust_iff M 1 M unit_nonneg hM).1 h
            omega
          · exact extend M hM (Int.le_refl M)
        · constructor
          · intro free hf
            exact robust_box_iff _ _ _ _ _ hr.1 hs0 hD hf
          · intro h
            have hneg : -(M+V) ≤ M+V := by omega
            have z := h 0 (M+V) (by decide) (by decide) hneg (Int.le_refl (M+V))
            simp at z

def Dot2 (x y : Int × Int) : Int := x.1*y.1+x.2*y.2
def NormSq (x : Int × Int) : Int := Dot2 x x

-- Orthogonal coordinate pulses have exactly the same squared norm budget.
-- Their retained margin and projected second contribution instantiate the
-- sharp scalar and box thresholds, not a claim about the full model.
theorem T80 (base alpha beta B scale retention D : Int)
    (hm : 0 ≤ base) (ha : 0 ≤ alpha) (hb : 0 < beta) (hB : 0 < B)
    (hs : 0 < scale) (hr : 0 ≤ retention ∧ retention ≤ scale) (hD : 0 ≤ D) :
    let u1 : Int × Int := (B,0)
    let u2 : Int × Int := (0,B)
    let M := base+Dot2 (alpha,beta) u1
    let V := Dot2 (alpha,beta) u2
    NormSq u1 = B*B ∧ NormSq u2 = B*B ∧ Dot2 u1 u2 = 0 ∧
    (Robust M 1 D ↔ D < M) ∧
    (Robust (scale*(M+V)) retention D ↔ retention*D < scale*(M+V)) ∧
    (∀ d, 0 ≤ d → Robust M 1 d → Robust (scale*(M+V)) retention d) ∧
    (¬ Robust M 1 M ∧ Robust (scale*(M+V)) retention M) ∧
    (∀ free, 0 ≤ free →
      (RobustBox (scale*(M+V)) retention scale D free ↔
       retention*D + scale*free < scale*(M+V))) ∧
    ¬ RobustBox (scale*(M+V)) retention scale 0 (M+V) := by
  dsimp [NormSq,Dot2]
  have hM : 0 ≤ base+alpha*B := Int.add_nonneg hm (Int.mul_nonneg ha (Int.le_of_lt hB))
  have hV : 0 < beta*B := Int.mul_pos hb hB
  have main := margin_radius_contract (base+alpha*B) (beta*B) scale retention D hM hV hs hr hD
  simpa using main

-- Static and dynamic controls operate on a scalar stopping score.
def BudgetClock (B t : Nat) (mid late : Int) : Int :=
  if t < B*56/100+2 then 0 else if t < B*76/100+2 then mid else late

def Correct (stop binding error : Int) : Bool :=
  decide (0 ≤ stop ∧ error < binding)

-- a is positive early distance to closure; b is nonnegative late deficit.
theorem T81 (a b cap binding error : Int) (B : Nat)
    (hb : 0 ≤ b) (hB : 9 ≤ B) :
    ((∃ c : Int, 0 ≤ c ∧ c ≤ cap ∧ -a+c < 0 ∧ 0 ≤ -b+c) ↔
     b < a ∧ b ≤ cap) ∧
    (∀ fast t, fast < B*56/100+2 → t ≤ fast → ∀ mid late,
      BudgetClock B t mid late = 0) ∧
    (∀ mid late, BudgetClock B (B-1) mid late = late) ∧
    (b ≤ cap → 0 ≤ b ∧ b ≤ cap ∧ 0 ≤ -b+BudgetClock B (B-1) b b) ∧
    (∀ stop, Correct stop binding error = true ↔ 0 ≤ stop ∧ error < binding) ∧
    (binding ≤ error → ∀ stop, Correct stop binding error = false) := by
  have h56 : ¬ B-1 < B*56/100+2 := by omega
  have h76 : ¬ B-1 < B*76/100+2 := by omega
  have at_end (mid late : Int) : BudgetClock B (B-1) mid late = late := by
    simp [BudgetClock,h56,h76]
  constructor
  · constructor
    · rintro ⟨c,hc0,hc1,hc2,hc3⟩
      omega
    · intro h
      refine ⟨b,hb,h.2,?_,?_⟩ <;> omega
  · constructor
    · intro fast t hf ht mid late
      have ht' : t < B*56/100+2 := by omega
      simp [BudgetClock,ht']
    · constructor
      · exact at_end
      · constructor
        · intro hc
          rw [at_end]
          omega
        · constructor
          · intro stop
            simp [Correct]
          · intro h stop
            have hn : ¬ error < binding := by omega
            simp [Correct,hn]

-- Finite injection argument without importing a finite-set library.
-- Remove the final image and compress the remaining codomain by one.
def BoundedInjection (n d : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < n → f i < d) ∧
  (∀ i j, i < n → j < n → f i = f j → i = j)

theorem finite_injection_bound (n d : Nat) (f : Nat → Nat)
    (h : BoundedInjection n d f) : n ≤ d := by
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
      have hn : n < n+1 := by omega
      have last := h.1 n hn
      have different (i : Nat) (hi : i < n) : f i ≠ f n := by
        intro eq
        have hlt : i < n+1 := by omega
        have he := h.2 i n hlt hn eq
        omega
      let g (i : Nat) := if f i < f n then f i else f i-1
      have gb : ∀ i, i < n → g i < d-1 := by
        intro i hi
        have hlt : i < n+1 := by omega
        have fi := h.1 i hlt
        have ne := different i hi
        unfold g
        split <;> omega
      have gi : ∀ i j, i < n → j < n → g i = g j → i = j := by
        intro i j hi hj eq
        have ni := different i hi
        have nj := different j hj
        have ai : i < n+1 := by omega
        have aj : j < n+1 := by omega
        apply h.2 i j ai aj
        by_cases li : f i < f n <;> by_cases lj : f j < f n <;>
          simp [g,li,lj] at eq <;> omega
      have reduced := ih (d-1) g ⟨gb,gi⟩
      omega

def Slot (offset i : Nat) : Nat := offset+i
def UnitReadout (i j : Nat) : Nat := if i=j then 1 else 0

-- Equality is feasible, but full-rank protection alone leaves zero write.
theorem T82 (d rDisj rStem rSeq rCap : Nat)
    (q : Nat → Int) (overlap : Int) :
    ((∃ f : Nat → Nat, BoundedInjection (rDisj+rStem+rSeq+rCap) d f) ↔
      rDisj+rStem+rSeq+rCap ≤ d) ∧
    (rDisj+rStem+rSeq+rCap ≤ d →
      (∀ i, i < rDisj → Slot 0 i < d) ∧
      (∀ i, i < rStem → Slot rDisj i < d) ∧
      (∀ i, i < rSeq → Slot (rDisj+rStem) i < d) ∧
      (∀ i, i < rCap → Slot (rDisj+rStem+rSeq) i < d)) ∧
    (∀ i j, i < rDisj → j < rStem →
      UnitReadout (Slot 0 i) (Slot rDisj j) = 0) ∧
    (∀ i j, i < rDisj+rStem → j < rSeq+rCap →
      UnitReadout i (Slot (rDisj+rStem) j) = 0) ∧
    (∀ i j, i < rSeq → j < rCap →
      UnitReadout (Slot (rDisj+rStem) i) (Slot (rDisj+rStem+rSeq) j) = 0) ∧
    (rDisj+rStem+rSeq+rCap < d →
      ∃ spare, rDisj+rStem+rSeq+rCap ≤ spare ∧ spare < d) ∧
    (rDisj+rStem+rSeq+rCap = d →
      ¬ ∃ spare, rDisj+rStem+rSeq+rCap ≤ spare ∧ spare < d) ∧
    (rDisj+rStem ≥ d → (∀ i, i < rDisj+rStem → q i = 0) →
      ∀ i, i < d → q i = 0) ∧
    (overlap ≠ 0 → ¬ ∃ fixed : Int, fixed = overlap ∧ fixed = 0) ∧
    (∀ shieldReadout target : Int, shieldReadout = target → shieldReadout = 0 → ¬ 0 < target) := by
  constructor
  · constructor
    · rintro ⟨f,hf⟩
      exact finite_injection_bound _ _ f hf
    · intro h
      refine ⟨fun i => i, ?_, ?_⟩
      · intro i hi
        change i < d
        omega
      · intro i j _hi _hj eq
        exact eq
  · constructor
    · intro h
      unfold Slot
      constructor
      · intro i hi
        omega
      · constructor
        · intro i hi
          omega
        · constructor <;> intro i hi <;> omega
    · constructor
      · intro i j hi _hj
        have ne : Slot 0 i ≠ Slot rDisj j := by
          unfold Slot
          omega
        simp [UnitReadout,ne]
      · constructor
        · intro i j hi _hj
          have ne : i ≠ Slot (rDisj+rStem) j := by
            unfold Slot
            omega
          simp [UnitReadout,ne]
        · constructor
          · intro i j hi _hj
            have ne : Slot (rDisj+rStem) i ≠ Slot (rDisj+rStem+rSeq) j := by
              unfold Slot
              omega
            simp [UnitReadout,ne]
          · constructor
            · intro h
              exact ⟨rDisj+rStem+rSeq+rCap,Nat.le_refl _,h⟩
            · constructor
              · intro h z
                rcases z with ⟨spare,hs1,hs2⟩
                omega
              · constructor
                · intro h hz i hi
                  exact hz i (by omega)
                · constructor
                  · intro h z
                    rcases z with ⟨fixed,hf,hz⟩
                    omega
                  · intro shieldReadout target heq hz
                    omega

end Round7

#print axioms Round7.T80
#print axioms Round7.T81
#print axioms Round7.T82
