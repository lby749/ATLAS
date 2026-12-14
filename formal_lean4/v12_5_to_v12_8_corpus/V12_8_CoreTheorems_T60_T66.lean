import Init

namespace WBLangV12_8

theorem T60_two_clock_reserve_slack
    (B K t_close : Nat) (hK : K ≤ B) (hc : t_close ≤ B - K) :
    K ≤ B - t_close ∧
      ∀ t_open : Nat, t_open < t_close →
        0 < t_close - t_open ∧
        t_open + (t_close - t_open) + K ≤ B := by
  constructor
  · omega
  · intro t_open hopen
    constructor <;> omega

theorem T61_exact_mqfr_sign_preservation
    (m F : Int) (hF : 0 < F) (hm : 0 < m) :
    (F < m ↔ ∀ d : Int, -F ≤ d → d ≤ F → 0 < m + d) ∧
    (m ≤ F ↔ ∃ d : Int, d = -m ∧ -F ≤ d ∧ d ≤ F ∧ m + d = 0) := by
  constructor
  · constructor
    · intro h d hlo hhi
      omega
    · intro hall
      have hp : 0 < m + (-F) := hall (-F) (by omega) (by omega)
      omega
  · constructor
    · intro h
      exact ⟨-m, rfl, by omega, by omega, by omega⟩
    · intro hex
      obtain ⟨d, hd, hlo, hhi, hz⟩ := hex
      omega

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

abbrev Vec2 := Int × Int

def matSub (s t : Mat2) : Mat2 :=
  ⟨s.a - t.a, s.b - t.b, s.c - t.c, s.d - t.d⟩

def matMul (s t : Mat2) : Mat2 :=
  ⟨s.a * t.a + s.b * t.c, s.a * t.b + s.b * t.d,
   s.c * t.a + s.d * t.c, s.c * t.b + s.d * t.d⟩

def transpose2 (s : Mat2) : Mat2 :=
  ⟨s.a, s.c, s.b, s.d⟩

def act2 (s : Mat2) (x : Vec2) : Vec2 :=
  (s.a * x.1 + s.b * x.2, s.c * x.1 + s.d * x.2)

def normSq2 (x : Vec2) : Int :=
  x.1 * x.1 + x.2 * x.2

def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def Z2 : Mat2 := ⟨0, 0, 0, 0⟩
def A2 : Mat2 := ⟨1, 4, 0, 1⟩
def B2 : Mat2 := transpose2 A2
def e2 : Vec2 := (0, 1)

theorem T62_nonnormal_switching_counterexample :
    matMul (matSub A2 I2) (matSub A2 I2) = Z2 ∧
    matMul (matSub B2 I2) (matSub B2 I2) = Z2 ∧
    matMul A2 B2 ≠ matMul B2 A2 ∧
    act2 (matMul B2 A2) e2 = (4, 17) ∧
    normSq2 (act2 (matMul B2 A2) e2) = 305 ∧
    16 * normSq2 e2 < normSq2 (act2 (matMul B2 A2) e2) := by
  decide

theorem T63_uniform_contraction_envelope
    (b : Nat → Nat) (D q j M : Nat)
    (hD : 0 < D) (hq : q ≤ D) (hj : j = 0) (h0 : b 0 ≤ M)
    (hstep : ∀ t : Nat, b (t + 1) * D ≤ q * b t + j * D) :
    (∀ t : Nat, b t ≤ M) ∧
    (∀ t : Nat, b (t + 1) ≤ b t) ∧
    (q < D →
      (∀ t : Nat, 0 < b t → b (t + 1) < b t) ∧
      (0 < b 0 → ∀ t : Nat, b (t + 1) < b 0)) := by
  have step (t : Nat) : b (t + 1) * D ≤ q * b t := by
    calc
      b (t + 1) * D ≤ q * b t + j * D := hstep t
      _ = q * b t := by rw [hj, Nat.zero_mul, Nat.add_zero]
  have down (t : Nat) : b (t + 1) ≤ b t := by
    have hb : b (t + 1) * D ≤ D * b t :=
      Nat.le_trans (step t) (Nat.mul_le_mul_right (b t) hq)
    rw [Nat.mul_comm D (b t)] at hb
    by_cases h : b (t + 1) ≤ b t
    · exact h
    · have hr : b t < b (t + 1) := by omega
      have hbad := Nat.mul_lt_mul_of_pos_right hr hD
      omega
  have env (t : Nat) : b t ≤ M := by
    induction t with
    | zero => exact h0
    | succ s ih => exact Nat.le_trans (down s) ih
  refine ⟨env, down, ?_⟩
  intro hqStrict
  have decay (t : Nat) (hp : 0 < b t) : b (t + 1) < b t := by
    have hb : b (t + 1) * D < D * b t :=
      Nat.lt_of_le_of_lt (step t) (Nat.mul_lt_mul_of_pos_right hqStrict hp)
    rw [Nat.mul_comm D (b t)] at hb
    by_cases h : b (t + 1) < b t
    · exact h
    · have hr : b t ≤ b (t + 1) := by omega
      have hbad := Nat.mul_le_mul_right D hr
      omega
  refine ⟨decay, ?_⟩
  intro hp t
  induction t with
  | zero => exact decay 0 hp
  | succ s ih => exact Nat.lt_of_le_of_lt (down (s + 1)) ih

def dot : (d : Nat) → (Fin d → Int) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | n + 1, u, v =>
      u 0 * v 0 + dot n (fun i => u i.succ) (fun i => v i.succ)

private theorem dot_update (alpha : Int) (d : Nat) :
    ∀ u h v : Fin d → Int,
      dot d u (fun i => h i + alpha * v i) =
        dot d u h + alpha * dot d u v := by
  induction d with
  | zero =>
      intro u h v
      change (0 : Int) = 0 + alpha * 0
      simp
  | succ n ih =>
      intro u h v
      let us : Fin n → Int := fun i => u i.succ
      let hs : Fin n → Int := fun i => h i.succ
      let vs : Fin n → Int := fun i => v i.succ
      change
        u 0 * (h 0 + alpha * v 0) + dot n us (fun i => hs i + alpha * vs i) =
          (u 0 * h 0 + dot n us hs) + alpha * (u 0 * v 0 + dot n us vs)
      have swap : u 0 * (alpha * v 0) = alpha * (u 0 * v 0) := by
        rw [← Int.mul_assoc, Int.mul_comm (u 0) alpha, Int.mul_assoc]
      rw [ih us hs vs, Int.mul_add (u 0) (h 0) (alpha * v 0),
        Int.mul_add alpha (u 0 * v 0) (dot n us vs), swap]
      omega

theorem T64_readout_nullspace_exact_invariance
    {d k : Nat} (rows : Fin k → Fin d → Int) (v : Fin d → Int)
    (hnull : ∀ i : Fin k, dot d (rows i) v = 0) :
    ∀ (alpha : Int) (h : Fin d → Int) (i : Fin k),
      dot d (rows i) (fun s => h s + alpha * v s) = dot d (rows i) h := by
  intro alpha h i
  rw [dot_update alpha d (rows i) h v, hnull i, Int.mul_zero, Int.add_zero]

abbrev AxisSpace := Int × Vec2

def OnAxis (x : AxisSpace) : Prop :=
  x.2 = (0, 0)

def blockLift (s : Mat2) (x : AxisSpace) : AxisSpace :=
  (x.1, act2 s x.2)

def dot3 (x y : AxisSpace) : Int :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

def witness65 : AxisSpace := (0, e2)

private theorem blockLift_fixes_axis
    (s : Mat2) (x : AxisSpace) (hx : OnAxis x) : blockLift s x = x := by
  rcases x with ⟨z, p⟩
  change p = (0, 0) at hx
  subst p
  change (z, (s.a * 0 + s.b * 0, s.c * 0 + s.d * 0)) = (z, (0, 0))
  simp

theorem T65_subspace_protected_composition
    {d : Nat} (P : (Fin d → Int) → Prop)
    (R₁ R₂ : (Fin d → Int) → (Fin d → Int))
    (h₁ : ∀ x, P x → R₁ x = x) (h₂ : ∀ x, P x → R₂ x = x) :
    (∀ x, P x → (R₂ ∘ R₁) x = x) ∧
    (∀ x, OnAxis x → blockLift A2 x = x ∧ blockLift B2 x = x) ∧
    (∀ x, OnAxis x → dot3 x witness65 = 0) ∧
    blockLift B2 (blockLift A2 witness65) ≠
      blockLift A2 (blockLift B2 witness65) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    change R₂ (R₁ x) = x
    rw [h₁ x hx, h₂ x hx]
  · intro x hx
    exact ⟨blockLift_fixes_axis A2 x hx, blockLift_fixes_axis B2 x hx⟩
  · intro x hx
    rcases x with ⟨z, p⟩
    change p = (0, 0) at hx
    subst p
    change z * 0 + (0 : Int) * 0 + (0 : Int) * 1 = 0
    simp
  · decide

def bitValue : Bool → Nat
  | false => 0
  | true => 1

def rescued (base treat : Bool) : Bool :=
  if base then false else treat

def countTrueN : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => bitValue (f 0) + countTrueN n (fun i => f i.succ)

def countTrue {n : Nat} (f : Fin n → Bool) : Nat :=
  countTrueN n f

def countRescued {n : Nat} (base treat : Fin n → Bool) : Nat :=
  countTrue (n := n) (fun i => rescued (base i) (treat i))

private theorem bit_split
    (b t : Bool) (h : b = true → t = true) :
    bitValue t = bitValue b + bitValue (rescued b t) := by
  cases b with
  | false => cases t <;> rfl
  | true =>
      have ht : t = true := h rfl
      subst t
      rfl

private theorem count_split (n : Nat) :
    ∀ base treat : Fin n → Bool,
      (∀ i, base i = true → treat i = true) →
      countTrue treat = countTrue base + countRescued base treat := by
  induction n with
  | zero =>
      intro base treat _
      rfl
  | succ k ih =>
      intro base treat h
      let bs : Fin k → Bool := fun i => base i.succ
      let ts : Fin k → Bool := fun i => treat i.succ
      have htail := ih bs ts (fun i => h i.succ)
      have hhead := bit_split (base 0) (treat 0) (h 0)
      change
        bitValue (treat 0) + countTrue ts =
          (bitValue (base 0) + countTrue bs) +
          (bitValue (rescued (base 0) (treat 0)) + countRescued bs ts)
      omega

theorem T66_zero_regression_exact_dominance
    {n : Nat} (base treat : Fin n → Bool)
    (h : ∀ i, base i = true → treat i = true) :
    countTrue treat = countTrue base + countRescued base treat ∧
    countTrue treat ≥ countTrue base := by
  have he := count_split n base treat h
  exact ⟨he, by omega⟩

end WBLangV12_8
