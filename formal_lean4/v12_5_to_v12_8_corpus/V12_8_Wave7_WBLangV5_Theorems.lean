import Init

namespace WBLangV128Wave7

inductive Op where
  | WEIGHT
  | CONNECT
  | RESIDUAL
  | ACTIVATION
  | STATE_FILTER

abbrev State := Op → Int
abbrev Mask := Op → Bool
abbrev Quota := Op → Nat

structure Block where
  weight : Int
  route : Int
  tangent : Int
  lo : Int
  hi : Int
  ordered : lo ≤ hi
  pull : Nat

def clip (lo hi x : Int) : Int := max lo (min hi x)

def pullDelta (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let k : Int := Int.ofNat (n + 1)
    clip (-k) k (-x)

def raw (b : Block) (s : State) (d : Nat) : Op → Int
  | .WEIGHT => b.weight
  | .CONNECT => b.route
  | .RESIDUAL => (d : Int) * b.tangent
  | .ACTIVATION => clip b.lo b.hi (s .ACTIVATION) - s .ACTIVATION
  | .STATE_FILTER => pullDelta (s .STATE_FILTER) (d * b.pull)

def effect (b : Block) (s : State) (d : Nat) (mask : Mask) (i : Op) : Int :=
  if mask i = true then raw b s d i else 0

def step (b : Block) (s : State) (d : Nat) (mask : Mask) : State :=
  fun i => s i + effect b s d mask i

private theorem step_diff (b : Block) (s : State) (d : Nat)
    (mask : Mask) (i : Op) :
    step b s d mask i - s i = effect b s d mask i := by
  change s i + effect b s d mask i - s i = effect b s d mask i
  omega

def budget (q : Quota) : Nat :=
  q .WEIGHT + q .CONNECT + q .RESIDUAL + q .ACTIVATION + q .STATE_FILTER

def perturb (s s' : State) : Nat :=
  budget (fun i => (s' i - s i).natAbs)

def Checked (b : Block) (domain : State → Nat → Prop) (q : Quota) : Prop :=
  ∀ (s : State) (d : Nat), domain s d →
    ∀ i : Op, (raw b s d i).natAbs ≤ q i

private theorem budget_mono {f g : Quota} (h : ∀ i, f i ≤ g i) :
    budget f ≤ budget g :=
  Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (h .WEIGHT) (h .CONNECT)) (h .RESIDUAL))
      (h .ACTIVATION))
    (h .STATE_FILTER)

theorem T77_five_primitive_subcritical_budget_composition
    (b : Block) (domain : State → Nat → Prop) (q : Quota)
    (s : State) (d : Nat) (mask : Mask) (Bsub Bcrit : Nat)
    (hc : Checked b domain q) (hs : domain s d)
    (hsub : budget q ≤ Bsub) (hgap : Bsub < Bcrit) :
    perturb s (step b s d mask) ≤ budget q ∧
    perturb s (step b s d mask) < Bcrit ∧
    ∀ i, mask i = false → step b s d mask i - s i = 0 := by
  have htot : perturb s (step b s d mask) ≤ budget q := by
    unfold perturb
    apply budget_mono
    intro i
    change (step b s d mask i - s i).natAbs ≤ q i
    rw [step_diff]
    cases h : mask i with
    | false => simp [effect, h]
    | true => simpa [effect, h] using hc s d hs i
  refine ⟨htot, by omega, ?_⟩
  intro i hi
  rw [step_diff]
  simp [effect, hi]

def delivered (latched : Bool) (T0 : Nat) (g : Nat → Nat) (t : Nat) : Nat :=
  if latched = true ∧ t < T0 then g t else 0

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

private theorem prefixSum_mono {f h : Nat → Nat} :
    ∀ n, (∀ t, t < n → f t ≤ h t) → prefixSum f n ≤ prefixSum h n
  | 0, _ => Nat.le_refl 0
  | n + 1, hb => by
    have ih := prefixSum_mono n (fun t ht => hb t (Nat.lt_succ_of_lt ht))
    have hl := hb n (Nat.lt_succ_self n)
    simpa [prefixSum] using Nat.add_le_add ih hl

private theorem prefixSum_const (c : Nat) : ∀ n, prefixSum (fun _ => c) n = n * c
  | 0 => by simp [prefixSum]
  | n + 1 => by
    rw [prefixSum, prefixSum_const c n, Nat.succ_mul]

private theorem prefixSum_zero_after (f : Nat → Nat) (T0 : Nat)
    (hz : ∀ t, T0 ≤ t → f t = 0) :
    ∀ k, prefixSum f (T0 + k) = prefixSum f T0
  | 0 => by simp
  | k + 1 => by
    have hstep : T0 + (k + 1) = (T0 + k) + 1 := by omega
    rw [hstep, prefixSum, hz (T0 + k) (by omega), Nat.add_zero]
    exact prefixSum_zero_after f T0 hz k

private theorem prefixSum_le_prefix (f : Nat → Nat) :
    ∀ m n, m ≤ n → prefixSum f m ≤ prefixSum f n
  | m, 0, h => by
    have hm : m = 0 := by omega
    subst hm
    exact Nat.le_refl 0
  | m, n + 1, h => by
    by_cases hmn : m ≤ n
    · have ih := prefixSum_le_prefix f m n hmn
      have hle : prefixSum f n ≤ prefixSum f n + f n := Nat.le_add_right _ _
      exact Nat.le_trans ih hle
    · have heq : m = n + 1 := by omega
      subst heq
      exact Nat.le_refl _

theorem T78_latched_zerotail_cumulative_dose_bound_and_tightness
    (latched : Bool) (T0 gmax : Nat) (g : Nat → Nat)
    (hbound : ∀ t, g t ≤ gmax) :
    (∀ t, T0 ≤ t → delivered latched T0 g t = 0) ∧
    (∀ n, prefixSum (delivered latched T0 g) n ≤ T0 * gmax) ∧
    prefixSum (delivered true T0 (fun _ => gmax)) T0 = T0 * gmax := by
  have hzero : ∀ t, T0 ≤ t → delivered latched T0 g t = 0 := by
    intro t ht
    unfold delivered
    have hnot : ¬ (latched = true ∧ t < T0) := by omega
    simp [hnot]
  have hle_T0 : prefixSum (delivered latched T0 g) T0 ≤ T0 * gmax := by
    have h1 : prefixSum (delivered latched T0 g) T0 ≤ prefixSum (fun _ => gmax) T0 := by
      apply prefixSum_mono
      intro t _
      unfold delivered
      by_cases hcond : latched = true ∧ t < T0
      · simp [hcond, hbound t]
      · simp [hcond]
    simpa [prefixSum_const] using h1
  have hall : ∀ n, prefixSum (delivered latched T0 g) n ≤ T0 * gmax := by
    intro n
    by_cases hle : n ≤ T0
    · exact Nat.le_trans (prefixSum_le_prefix _ n T0 hle) hle_T0
    · have hk : n = T0 + (n - T0) := by omega
      rw [hk, prefixSum_zero_after (delivered latched T0 g) T0 hzero (n - T0)]
      exact hle_T0
  have htight : prefixSum (delivered true T0 (fun _ => gmax)) T0 = T0 * gmax := by
    have heq : ∀ n, n ≤ T0 → prefixSum (delivered true T0 (fun _ => gmax)) n = n * gmax := by
      intro n
      induction n with
      | zero =>
        intro _
        simp [prefixSum]
      | succ k ih =>
        intro hk
        rw [prefixSum, ih (by omega)]
        have hlt : k < T0 := by omega
        simp [delivered, hlt, Nat.succ_mul]
    exact heq T0 (Nat.le_refl T0)
  exact ⟨hzero, hall, htight⟩

def deadzoneGate (x tau : Int) : Int :=
  if x ≤ tau then 0 else x - tau

theorem T79_cross_quantization_deadzone_margin_preservation
    (s_ref s_tgt tau eps m : Int)
    (heps : 0 ≤ eps) (hm : 0 ≤ m)
    (hquant : s_tgt - s_ref ≤ eps)
    (hmargin : s_ref + eps + m ≤ tau) :
    s_ref + m ≤ tau ∧
    s_tgt + m ≤ tau ∧
    deadzoneGate s_tgt tau = 0 ∧
    (0 < m → s_tgt < tau) := by
  have h0 : s_ref + m ≤ tau := by omega
  have h1 : s_tgt + m ≤ tau := by omega
  have h2 : s_tgt ≤ tau := by omega
  refine ⟨h0, h1, ?_, ?_⟩
  · unfold deadzoneGate
    simp [h2]
  · intro hpos
    omega

#print axioms T77_five_primitive_subcritical_budget_composition
#print axioms T78_latched_zerotail_cumulative_dose_bound_and_tightness
#print axioms T79_cross_quantization_deadzone_margin_preservation

end WBLangV128Wave7
