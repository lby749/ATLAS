import Init

namespace WBLangV12_7_T54_T59

-- A signed margin stays negative when the fixed allocations exceed free VRAM.
theorem T54_vram_mutually_exclusive_admission
    (M_weights M_KV M_ws M_rt M_free : Int) :
    (M_KV ≤ M_free - (M_weights + M_ws + M_rt) ↔
      M_weights + M_KV + M_ws + M_rt ≤ M_free) ∧
    ((13783 : Int) + 160 + 73 + 256 ≤ 14807) := by
  constructor
  · constructor <;> intro h <;> omega
  · decide

def clampBox (B x : Int) : Int :=
  if x < -B then -B else if B < x then B else x

def dotI : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + dotI xs ys

private theorem clampBox_bounds (B x : Int) (hB : 0 ≤ B) :
    -B ≤ clampBox B x ∧ clampBox B x ≤ B := by
  constructor <;> unfold clampBox
  all_goals
    split
    · omega
    · split <;> omega

private theorem square_le_of_box {B z : Int} (hB : 0 ≤ B)
    (hlo : -B ≤ z) (hhi : z ≤ B) : z * z ≤ B * B := by
  have squareMono (a : Int) (ha : 0 ≤ a) (hab : a ≤ B) :
      a * a ≤ B * B :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hab ha)
      (Int.mul_le_mul_of_nonneg_left hab hB)
  by_cases hz : 0 ≤ z
  · exact squareMono z hz hhi
  · have hn : 0 ≤ -z := by omega
    have hnb : -z ≤ B := by omega
    calc
      z * z = (-z) * (-z) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      _ ≤ B * B := squareMono (-z) hn hnb

private theorem dotI_clamped_le (B : Int) (hB : 0 ≤ B) (raw : List Int) :
    dotI (raw.map (clampBox B)) (raw.map (clampBox B)) ≤
      Int.ofNat raw.length * (B * B) := by
  induction raw with
  | nil =>
      change (0 : Int) ≤ 0 * (B * B)
      omega
  | cons x xs ih =>
      have hx := clampBox_bounds B x hB
      have hsquare := square_le_of_box hB hx.1 hx.2
      change
        clampBox B x * clampBox B x +
            dotI (xs.map (clampBox B)) (xs.map (clampBox B)) ≤
          Int.ofNat (xs.length + 1) * (B * B)
      have hlen : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
      rw [hlen, Int.add_mul, Int.one_mul,
        Int.add_comm (Int.ofNat xs.length * (B * B)) (B * B)]
      exact Int.add_le_add hsquare ih

-- The list stores the k selected coordinates. Omitted coordinates are zero.
theorem T55_subneuron_box_clamp_l_inf_and_l2_bound
    (B x : Int) (hB : 0 ≤ B) (k : Nat) (raw : List Int)
    (hk : raw.length = k) :
    (-B ≤ clampBox B x ∧ clampBox B x ≤ B) ∧
    (clampBox B x * clampBox B x ≤ B * B) ∧
    (let v := raw.map (clampBox B); dotI v v ≤ Int.ofNat k * (B * B)) := by
  have hx := clampBox_bounds B x hB
  have hnorm := dotI_clamped_le B hB raw
  rw [hk] at hnorm
  exact ⟨hx, square_le_of_box hB hx.1 hx.2, hnorm⟩

def factorialN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorialN n

def choose (m j : Nat) : Nat :=
  if j ≤ m then factorialN m / (factorialN j * factorialN (m - j)) else 0

def tailSum (m k : Nat) : Nat :=
  ((List.range (k + 1)).map (fun j => choose m j)).sum

-- The pair stores the exact, unreduced numerator and denominator.
def exactTwoSidedP (m k : Nat) : Nat × Nat :=
  let denom := 2 ^ m
  (min denom (2 * tailSum m k), denom)

def mcnemarP (b c : Nat) : Nat × Nat :=
  exactTwoSidedP (b + c) (min b c)

private theorem choose_of_le {m j : Nat} (hj : j ≤ m) :
    choose m j = factorialN m / (factorialN j * factorialN (m - j)) := by
  unfold choose
  split
  · rfl
  · contradiction

theorem T56_two_way_mcnemar_symmetry (b c : Nat) :
    (∀ m j : Nat, j ≤ m → choose m j = choose m (m - j)) ∧
    min b c = min c b ∧
    b + c = c + b ∧
    tailSum (b + c) (min b c) = tailSum (c + b) (min c b) ∧
    mcnemarP b c = mcnemarP c b := by
  have hmin : min b c = min c b := Nat.min_comm b c
  have htotal : b + c = c + b := Nat.add_comm b c
  refine ⟨?_, hmin, htotal, ?_, ?_⟩
  · intro m j hj
    have hsub : m - j ≤ m := by omega
    have hback : m - (m - j) = j := by omega
    rw [choose_of_le hj, choose_of_le hsub, hback,
      Nat.mul_comm (factorialN j) (factorialN (m - j))]
  · rw [htotal, hmin]
  · unfold mcnemarP
    rw [htotal, hmin]

-- These occupancy bounds concern shared memory only.
theorem T57_turing_smem_occupancy_cta_bound (perCtaBytes : Nat) :
    (perCtaBytes ≤ 24576 → 2 * perCtaBytes ≤ 65536) ∧
    (65536 < 2 * (49152 : Nat)) ∧
    (∀ ctaCount : Nat, ctaCount * 49152 ≤ 65536 → ctaCount ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    omega
  · decide
  · intro ctaCount h
    omega

theorem T58_proportional_budget_positive_headroom (B : Int) (hB : 100 ≤ B) :
    let w2 := (76 * B) / 100
    w2 < B ∧ (24 * B) / 100 ≤ B - w2 := by
  change (76 * B) / 100 < B ∧ (24 * B) / 100 ≤ B - (76 * B) / 100
  constructor <;> omega

def SupportedOn (S : List Nat) (delta : Nat → Int) : Prop :=
  ∀ i, i ∉ S → delta i = 0

def updated (state delta : Nat → Int) : Nat → Int :=
  fun i => state i + delta i

theorem T59_coalition_disjoint_selective_support
    (S1 S2 : List Nat) (hdis : ∀ i, i ∈ S1 → i ∉ S2)
    (state delta1 delta2 : Nat → Int)
    (hs1 : SupportedOn S1 delta1) (hs2 : SupportedOn S2 delta2) :
    (∀ i, i ∈ S2 → updated state delta1 i = state i) ∧
    (∀ i, i ∈ S1 → updated state delta2 i = state i) := by
  constructor
  · intro i hi
    have hn : i ∉ S1 := fun hm => hdis i hm hi
    change state i + delta1 i = state i
    rw [hs1 i hn, Int.add_zero]
  · intro i hi
    change state i + delta2 i = state i
    rw [hs2 i (hdis i hi), Int.add_zero]

#print axioms T54_vram_mutually_exclusive_admission
#print axioms T55_subneuron_box_clamp_l_inf_and_l2_bound
#print axioms T56_two_way_mcnemar_symmetry
#print axioms T57_turing_smem_occupancy_cta_bound
#print axioms T58_proportional_budget_positive_headroom
#print axioms T59_coalition_disjoint_selective_support

end WBLangV12_7_T54_T59
