import Init

namespace Wave11

def history {α : Type} (pick : List α → α) : Nat → List α
  | 0 => []
  | n + 1 =>
    let xs := history pick n
    pick xs :: xs

theorem T94_quant_pair_margin {a b aq bq et er : Int}
    (ha : a - et ≤ aq) (hb : bq ≤ b + er)
    (hgap : et + er < a - b) : bq < aq := by
  omega

theorem T94_zero_recompile_greedy_parity {α : Type} (refPick qPick : List α → α)
    (s u : List α → α → Int) (n : Nat) (eta m : Int)
    (hm : 2 * eta < m)
    (href : ∀ i : Nat, i < n → ∀ v : α,
      v ≠ refPick (history refPick i) →
      m ≤ s (history refPick i) (refPick (history refPick i)) -
          s (history refPick i) v)
    (herr : ∀ i : Nat, i < n → ∀ v : α,
      s (history refPick i) v - eta ≤ u (history refPick i) v ∧
      u (history refPick i) v ≤ s (history refPick i) v + eta)
    (hq : ∀ (xs : List α) (v : α), u xs v ≤ u xs (qPick xs)) :
    history qPick n = history refPick n := by
  have step : ∀ i : Nat, i < n →
      qPick (history refPick i) = refPick (history refPick i) := by
    intro i hi
    let xs := history refPick i
    change qPick xs = refPick xs
    by_cases h : qPick xs = refPick xs
    · exact h
    · have hg : m ≤ s xs (refPick xs) - s xs (qPick xs) :=
        href i hi (qPick xs) h
      have ha : s xs (refPick xs) - eta ≤ u xs (refPick xs) :=
        (herr i hi (refPick xs)).1
      have hb : u xs (qPick xs) ≤ s xs (qPick xs) + eta :=
        (herr i hi (qPick xs)).2
      have hbad : u xs (qPick xs) < u xs (refPick xs) :=
        T94_quant_pair_margin ha hb (by omega)
      have hbest := hq xs (refPick xs)
      omega
  have go : ∀ j : Nat, j ≤ n → history qPick j = history refPick j := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hs := step j (by omega)
      change qPick (history qPick j) :: history qPick j =
        refPick (history refPick j) :: history refPick j
      rw [hp, hs]
  exact go n (Nat.le_refl n)

def demoA (i : Nat) : Int := if i = 19 then 1 else 4

def demoParity (n : Nat) : Prop :=
  ∀ i : Nat, i < n → (1 : Int) < demoA i - 1

theorem T94b_parity_counterexample_19_128 : demoParity 19 ∧ ¬ demoParity 128 := by
  constructor
  · intro i hi
    unfold demoA
    split <;> omega
  · intro h
    have hn := h 19 (by decide)
    change (1 : Int) < 1 - 1 at hn
    omega

-- The pair stores selected gap loss and escalation count.
def route (g tau lo hi : Nat) : Nat × Nat :=
  if g < tau then (hi, 1) else (lo, 0)

theorem T95_step_fluid_rescue_window (g tau lo hi : Nat) (he : hi ≤ lo) :
    let r := route g tau lo hi
    (tau ≤ g → lo < g → r.1 < g ∧ r.2 = 0) ∧
    ((g ≤ lo ∧ r.1 < g) ↔ (hi < g ∧ g ≤ lo ∧ g < tau)) ∧
    (g ≤ hi → g ≤ lo ∧ g ≤ r.1) ∧
    (tau ≤ g → g ≤ lo → g ≤ r.1) := by
  by_cases h : g < tau
  · have hr : route g tau lo hi = (hi, 1) := by simp [route, h]
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ht
      exact False.elim (by omega)
    · exact ⟨fun s => ⟨s.2, s.1, h⟩,
             fun s => ⟨s.2.1, s.1⟩⟩
    · intro hg
      exact ⟨Nat.le_trans hg he, hg⟩
    · intro ht
      exact False.elim (by omega)
  · have hr : route g tau lo hi = (lo, 0) := by simp [route, h]
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ hl
      exact ⟨hl, rfl⟩
    · constructor
      · intro s
        have hl : g ≤ lo := s.1
        have hh : lo < g := s.2
        exact False.elim (by omega)
      · intro s
        exact False.elim (h s.2.2)
    · intro hh
      exact ⟨Nat.le_trans hh he, Nat.le_trans hh he⟩
    · intro _ hl
      exact hl

def roundCenter (L : Nat) : Nat := (13 * L + 10) / 20
def safeCenter (L : Nat) : Nat := min (roundCenter L) (L - 3)
def bandLo (L r : Nat) : Nat := max 1 (safeCenter L - r)
def bandHi (L r : Nat) : Nat := min (L - 3) (safeCenter L + r)
def bandWidth (L r : Nat) : Nat := bandHi L r - bandLo L r + 1

theorem T96_cross_arch_depth_band_invariants (L r eps : Nat) (hL : 6 ≤ L) :
    20 * roundCenter L ≤ 13 * L + 10 ∧
    13 * L < 20 * roundCenter L + 10 ∧
    roundCenter (L + 20) = roundCenter L + 13 ∧
    1 ≤ bandLo L r ∧
    bandLo L r ≤ safeCenter L ∧
    safeCenter L ≤ bandHi L r ∧
    bandHi L r ≤ L - 3 ∧
    bandWidth L r ≤ min (2 * r + 1) (L - 3) ∧
    bandWidth L r * eps ≤ min (2 * r + 1) (L - 3) * eps ∧
    (safeCenter 16 = 10 ∧ safeCenter 24 = 16 ∧ safeCenter 28 = 18 ∧
     safeCenter 36 = 23 ∧ safeCenter 40 = 26) := by
  have hrc1 : 20 * roundCenter L ≤ 13 * L + 10 := by
    unfold roundCenter; omega
  have hrc2 : 13 * L < 20 * roundCenter L + 10 := by
    unfold roundCenter; omega
  have hrc_per : roundCenter (L + 20) = roundCenter L + 13 := by
    unfold roundCenter; omega
  have hsc : 1 ≤ safeCenter L ∧ safeCenter L ≤ L - 3 := by
    unfold safeCenter roundCenter; omega
  have hlo1 : 1 ≤ bandLo L r := by
    unfold bandLo; omega
  have hlo2 : bandLo L r ≤ safeCenter L := by
    unfold bandLo; omega
  have hhi1 : safeCenter L ≤ bandHi L r := by
    unfold bandHi; omega
  have hhi2 : bandHi L r ≤ L - 3 := by
    unfold bandHi; omega
  have hbw : bandWidth L r ≤ min (2 * r + 1) (L - 3) := by
    unfold bandWidth bandLo bandHi safeCenter roundCenter; omega
  have hmul : bandWidth L r * eps ≤ min (2 * r + 1) (L - 3) * eps :=
    Nat.mul_le_mul_right eps hbw
  have hwit : safeCenter 16 = 10 ∧ safeCenter 24 = 16 ∧ safeCenter 28 = 18 ∧
      safeCenter 36 = 23 ∧ safeCenter 40 = 26 := by decide
  exact ⟨hrc1, hrc2, hrc_per, hlo1, hlo2, hhi1, hhi2, hbw, hmul, hwit⟩

end Wave11

#print axioms Wave11.T94_quant_pair_margin
#print axioms Wave11.T94_zero_recompile_greedy_parity
#print axioms Wave11.T94b_parity_counterexample_19_128
#print axioms Wave11.T95_step_fluid_rescue_window
#print axioms Wave11.T96_cross_arch_depth_band_invariants
