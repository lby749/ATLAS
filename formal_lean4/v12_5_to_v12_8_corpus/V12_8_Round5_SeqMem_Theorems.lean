import Init

-- Constant offset b cannot meet contradictory greedy margin constraints.
theorem T71 (a c b margin : Int) (h : a + c < 2 * margin)
    : ¬ (margin ≤ a + b ∧ margin ≤ c - b) := by
  intro both
  omega

-- Exact selected slot and independent readout coordinates.
def emit (enabled : Bool) (base : Int) (readout : Nat → Nat → Int)
    (slot coordinate : Nat) : Int :=
  if enabled then base + readout slot coordinate else base

theorem T72 (base : Int) (r : Nat → Nat → Int) (step observer : Nat)
    (orth : ∀ i j, i ≠ j → r i j = 0) (h : step ≠ observer) :
    emit true base r step observer = base ∧
    emit true base r step step = base + r step step := by
  simp [emit, orth step observer h]

theorem T72_bystander (base : Int) (r : Nat → Nat → Int) (s j : Nat) :
    emit false base r s j = base := by
  rfl

-- Abstract exact coordinate model of a constrained-subspace rotation.
-- Rotating the free coordinates preserves their squared radius by premise.
-- The fixed protected coordinate and a certified competing bound imply parity.
theorem T73 (p x y u v : Int) (competitor delta bound : Int)
    (radius : u*u + v*v = x*x + y*y)
    (cap : delta ≤ bound) (gap : competitor + bound < p) :
    p*p + (u*u + v*v) = p*p + (x*x + y*y) ∧
    competitor + delta < p := by
  constructor
  · rw [radius]
  · omega

#print axioms T71
#print axioms T72
#print axioms T72_bystander
#print axioms T73
