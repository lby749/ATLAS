import Init

-- Integer fixed-point abstraction: layer weights and aligned responses.
-- The native logits are not assumed globally linear.
theorem T74_depth_norm_hijack_dominance
    (baseSyn baseSem synSum semSum gammaSyn delta gammaSem mu : Int)
    (hbase : baseSem ≤ baseSyn)
    (hlower : gammaSyn * delta ≤ synSum)
    (hupper : semSum ≤ gammaSem * mu)
    (hdom : gammaSem * mu < gammaSyn * delta) :
    semSum < synSum ∧ baseSem + semSum < baseSyn + synSum := by
  constructor <;> omega

-- Two-coordinate orthogonal split: permitted and nuisance coordinates.
def projectAllowed (x : Int × Int) : Int × Int := (x.1, 0)
def nuisanceReadout (n : Int) (x : Int × Int) : Int := n * x.2
def nonlinearPullback (x : Int × Int) : Int × Int :=
  (x.1, x.1 * x.1 + x.2)

-- Arbitrary coordinate-space dimension, represented without importing Mathlib.
def projectMask (keep : Nat → Bool) (x : Nat → Int) : Nat → Int :=
  fun i => if keep i then x i else 0

-- Exact annihilation after the final projection for every map and every
-- omitted coordinate, together with a concrete one-sided counterexample.
theorem T75_double_projection_nullspace_exactness
    (keep : Nat → Bool) (f : (Nat → Int) → Nat → Int)
    (x : Nat → Int) (i : Nat) (omitted : keep i = false) :
    projectMask keep (f (projectMask keep x)) i = 0 ∧
    nuisanceReadout 1 (nonlinearPullback (projectAllowed (1, 0))) = 1 := by
  constructor
  · simp [projectMask, omitted]
  · decide

def relu (x : Int) : Int := if x ≤ 0 then 0 else x
def deadzone (a b ta tb : Int) : Int := relu (a-ta) * relu (b-tb)

-- One robustly inactive axis is enough. The perturbation bound is a
-- supplied premise; no device-dependent error bound follows from algebra.
theorem T76_cross_arch_deadzone_quantization_transfer
    (a b ta tb da db eps : Int)
    (ha : -eps ≤ da ∧ da ≤ eps) (hb : -eps ≤ db ∧ db ≤ eps)
    (margin : a + eps ≤ ta ∨ b + eps ≤ tb) :
    deadzone (a+da) (b+db) ta tb = 0 := by
  rcases margin with ma | mb
  · have hz : a+da-ta ≤ 0 := by omega
    simp [deadzone, relu, hz]
  · have hz : b+db-tb ≤ 0 := by omega
    simp [deadzone, relu, hz]

def masked (on : Bool) (x : Int) : Int := if on then x else 0
def total5 (a b c d e : Int) : Int := a+b+c+d+e

theorem masked_bounds (on : Bool) (x cap : Int)
    (h : -cap ≤ x ∧ x ≤ cap) :
    -masked on cap ≤ masked on x ∧ masked on x ≤ masked on cap := by
  cases on
  · simp [masked]
  · simpa [masked] using h

-- Actual increments must obey the local compile-time bounds on the
-- composed trajectory. This is an exact signed-coordinate ceiling.
theorem T77_five_primitive_subcritical_composition
    (ew ec er ea es : Bool) (w c r a s bw bc br ba bs budget : Int)
    (hw : -bw ≤ w ∧ w ≤ bw) (hc : -bc ≤ c ∧ c ≤ bc)
    (hr : -br ≤ r ∧ r ≤ br) (ha : -ba ≤ a ∧ a ≤ ba)
    (hs : -bs ≤ s ∧ s ≤ bs)
    (hbudget : total5 (masked ew bw) (masked ec bc) (masked er br)
                      (masked ea ba) (masked es bs) ≤ budget) :
    -budget ≤ total5 (masked ew w) (masked ec c) (masked er r)
                     (masked ea a) (masked es s) ∧
    total5 (masked ew w) (masked ec c) (masked er r)
           (masked ea a) (masked es s) ≤ budget ∧
    (∀ on (x : Int), on = false → masked on x = 0) := by
  obtain ⟨wl,wu⟩ := masked_bounds ew w bw hw
  obtain ⟨cl,cu⟩ := masked_bounds ec c bc hc
  obtain ⟨rl,ru⟩ := masked_bounds er r br hr
  obtain ⟨al,au⟩ := masked_bounds ea a ba ha
  obtain ⟨sl,su⟩ := masked_bounds es s bs hs
  unfold total5 at hbudget
  constructor
  · unfold total5
    omega
  · constructor
    · unfold total5
      omega
    · intro on x off
      simp [off, masked]

#print axioms T74_depth_norm_hijack_dominance
#print axioms T75_double_projection_nullspace_exactness
#print axioms T76_cross_arch_deadzone_quantization_transfer
#print axioms T77_five_primitive_subcritical_composition
