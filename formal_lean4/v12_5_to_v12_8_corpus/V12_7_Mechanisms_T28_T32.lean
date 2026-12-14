import Init

namespace WBLangV12_7_T28_T32

/-
The MMA model uses exact integer accumulators and does not model
finite-width overflow or saturation.

Vector addition and subtraction zero-extend the shorter input.
The dot product stops at the shorter input, which is equivalent to
zero extension for the dot product. These conventions make projection
well defined even when an arbitrary operator changes the list length.
-/

def dotI : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + dotI xs ys

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: vecScale c xs

def vecSub (xs ys : List Int) : List Int :=
  vecAdd xs (vecScale (-1) ys)

@[simp] theorem dotI_nil (ys : List Int) : dotI [] ys = 0 := by
  cases ys <;> rfl

@[simp] theorem dotI_nil_right (xs : List Int) : dotI xs [] = 0 := by
  cases xs <;> rfl

theorem dotI_comm (xs ys : List Int) : dotI xs ys = dotI ys xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
          change x * y + dotI xs ys = y * x + dotI ys xs
          rw [Int.mul_comm x y, ih ys]

theorem dotI_add_left (xs ys zs : List Int) :
    dotI (vecAdd xs ys) zs = dotI xs zs + dotI ys zs := by
  induction xs generalizing ys zs with
  | nil => simp [vecAdd, Int.zero_add]
  | cons x xs ih =>
      cases ys with
      | nil => simp [vecAdd, Int.add_zero]
      | cons y ys =>
          cases zs with
          | nil => simp
          | cons z zs =>
              change (x + y) * z + dotI (vecAdd xs ys) zs =
                (x * z + dotI xs zs) + (y * z + dotI ys zs)
              rw [Int.add_mul, ih ys zs]
              omega

theorem dotI_add_right (xs ys zs : List Int) :
    dotI xs (vecAdd ys zs) = dotI xs ys + dotI xs zs := by
  calc
    dotI xs (vecAdd ys zs) = dotI (vecAdd ys zs) xs := dotI_comm _ _
    _ = dotI ys xs + dotI zs xs := dotI_add_left _ _ _
    _ = dotI xs ys + dotI xs zs := by
      rw [dotI_comm ys xs, dotI_comm zs xs]

theorem dotI_smul_left (c : Int) (xs ys : List Int) :
    dotI (vecScale c xs) ys = c * dotI xs ys := by
  induction xs generalizing ys with
  | nil => simp [vecScale, Int.mul_zero]
  | cons x xs ih =>
      cases ys with
      | nil => simp [Int.mul_zero]
      | cons y ys =>
          change (c * x) * y + dotI (vecScale c xs) ys =
            c * (x * y + dotI xs ys)
          rw [ih ys, Int.mul_add, Int.mul_assoc]

theorem dotI_smul_right (c : Int) (xs ys : List Int) :
    dotI xs (vecScale c ys) = c * dotI xs ys := by
  calc
    dotI xs (vecScale c ys) = dotI (vecScale c ys) xs := dotI_comm _ _
    _ = c * dotI ys xs := dotI_smul_left _ _ _
    _ = c * dotI xs ys := by rw [dotI_comm ys xs]

theorem dotI_nonneg (xs ys : List Int)
    (hx : ∀ x, x ∈ xs → 0 ≤ x)
    (hy : ∀ y, y ∈ ys → 0 ≤ y) :
    0 ≤ dotI xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
          have hx0 : 0 ≤ x := hx x (by simp [List.mem_cons])
          have hy0 : 0 ≤ y := hy y (by simp [List.mem_cons])
          have hxt : ∀ u, u ∈ xs → 0 ≤ u := by
            intro u hu
            exact hx u (by simp [List.mem_cons, hu])
          have hyt : ∀ u, u ∈ ys → 0 ≤ u := by
            intro u hu
            exact hy u (by simp [List.mem_cons, hu])
          change 0 ≤ x * y + dotI xs ys
          exact Int.add_nonneg (Int.mul_nonneg hx0 hy0) (ih ys hxt hyt)

theorem dotI_append_split (a1 a2 b1 b2 : List Int)
    (h : a1.length = b1.length) :
    dotI (a1 ++ a2) (b1 ++ b2) = dotI a1 b1 + dotI a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
      cases b1 with
      | nil => simp [Int.zero_add]
      | cons y ys => simp only [List.length_nil, List.length_cons] at h <;> omega
  | cons x xs ih =>
      cases b1 with
      | nil => simp only [List.length_nil, List.length_cons] at h <;> omega
      | cons y ys =>
          have ht : xs.length = ys.length := by
            simp only [List.length_cons] at h
            omega
          simp only [List.cons_append, dotI, ih ys ht, Int.add_assoc]

/-- Sum exactly the finite indices from `lo` through `lo + len - 1`. -/
def sumWindow {n : Nat} (f : Fin n → Int) (lo : Nat) :
    (len : Nat) → lo + len ≤ n → Int
  | 0, _ => 0
  | len + 1, h =>
      sumWindow f lo len (by omega) + f ⟨lo + len, by omega⟩

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumWindow f 0 n (by omega)

private theorem sumWindow_split_zero {n : Nat} (f : Fin n → Int)
    (a b : Nat) (h : 0 + (a + b) ≤ n) :
    sumWindow f 0 (a + b) h =
      sumWindow f 0 a (by omega) + sumWindow f a b (by omega) := by
  induction b with
  | zero =>
      change sumWindow f 0 a (by omega) = sumWindow f 0 a (by omega) + 0
      rw [Int.add_zero]
  | succ b ih =>
      have he : (⟨0 + (a + b), by omega⟩ : Fin n) =
          ⟨a + b, by omega⟩ :=
        Fin.ext (Nat.zero_add (a + b))
      change
        sumWindow f 0 (a + b) (by omega) + f ⟨0 + (a + b), by omega⟩ =
          sumWindow f 0 a (by omega) +
            (sumWindow f a b (by omega) + f ⟨a + b, by omega⟩)
      rw [ih (by omega), he, Int.add_assoc]

def shiftFin {n : Nat} (off len : Nat) (h : off + len ≤ n)
    (k : Fin len) : Fin n :=
  ⟨off + k.val, by
    have hk := k.isLt
    omega⟩

private theorem sumWindow_shift {n m : Nat} (f : Fin n → Int)
    (off : Nat) (hm : off + m ≤ n) (lo len : Nat) (h : lo + len ≤ m) :
    sumWindow (fun k : Fin m => f (shiftFin off m hm k)) lo len h =
      sumWindow f (off + lo) len (by omega) := by
  induction len with
  | zero => rfl
  | succ len ih =>
      have he : shiftFin off m hm ⟨lo + len, by omega⟩ =
          (⟨off + lo + len, by omega⟩ : Fin n) :=
        Fin.ext ((Nat.add_assoc off lo len).symm)
      change
        sumWindow (fun k : Fin m => f (shiftFin off m hm k)) lo len (by omega) +
            f (shiftFin off m hm ⟨lo + len, by omega⟩) =
          sumWindow f (off + lo) len (by omega) +
            f ⟨off + lo + len, by omega⟩
      rw [ih (by omega), he]

private theorem sumFin_shift {n m : Nat} (f : Fin n → Int)
    (off : Nat) (hm : off + m ≤ n) :
    sumFin (fun k : Fin m => f (shiftFin off m hm k)) =
      sumWindow f off m hm :=
  sumWindow_shift (m := m) f off hm 0 m (by omega)

def mma {m n k : Nat} (A : Fin m → Fin k → Int)
    (B : Fin k → Fin n → Int) (C : Fin m → Fin n → Int)
    (i : Fin m) (j : Fin n) : Int :=
  C i j + sumFin (fun t : Fin k => A i t * B t j)

def mmaKSlice {m n k : Nat} (A : Fin m → Fin k → Int)
    (B : Fin k → Fin n → Int) (off len : Nat) (h : off + len ≤ k)
    (C : Fin m → Fin n → Int) : Fin m → Fin n → Int :=
  mma (fun i t => A i (shiftFin off len h t))
    (fun t j => B (shiftFin off len h t) j) C

/-- The second slice uses the first slice's output as its accumulator. -/
def mmaTwoKSlices {m n a b : Nat} (A : Fin m → Fin (a + b) → Int)
    (B : Fin (a + b) → Fin n → Int) (C : Fin m → Fin n → Int) :
    Fin m → Fin n → Int :=
  mmaKSlice A B a b (by omega)
    (mmaKSlice A B 0 a (by omega) C)

private theorem mmaTwoKSlices_eq {m n a b : Nat}
    (A : Fin m → Fin (a + b) → Int) (B : Fin (a + b) → Fin n → Int)
    (C : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    mmaTwoKSlices (a := a) (b := b) A B C i j = mma A B C i j := by
  let f : Fin (a + b) → Int := fun t => A i t * B t j
  change
    (C i j + sumFin (fun t : Fin a => f (shiftFin 0 a (by omega) t))) +
        sumFin (fun t : Fin b => f (shiftFin a b (by omega) t)) =
      C i j + sumWindow f 0 (a + b) (by omega)
  rw [sumFin_shift (m := a) f 0 (by omega),
    sumFin_shift (m := b) f a (by omega),
    sumWindow_split_zero f a b (by omega), Int.add_assoc]

def topRow (u : Fin 8) : Fin 16 :=
  ⟨u.val, by
    have hu := u.isLt
    omega⟩

def bottomRow (u : Fin 8) : Fin 16 :=
  ⟨8 + u.val, by
    have hu := u.isLt
    omega⟩

/-- Two K tiles for each of the two disjoint eight-row blocks. -/
def mmaFourTiles (A : Fin 16 → Fin 32 → Int)
    (B : Fin 32 → Fin 8 → Int) (C : Fin 16 → Fin 8 → Int)
    (i : Fin 16) (j : Fin 8) : Int :=
  if hi : i.val < 8 then
    mmaTwoKSlices (m := 8) (a := 16) (b := 16)
      (fun u => A (topRow u)) B (fun u => C (topRow u))
      ⟨i.val, hi⟩ j
  else
    mmaTwoKSlices (m := 8) (a := 16) (b := 16)
      (fun u => A (bottomRow u)) B (fun u => C (bottomRow u))
      ⟨i.val - 8, by
        have hib := i.isLt
        omega⟩ j

theorem T28_turing_sm75_int8_mma_4x_equiv
    (A : Fin 16 → Fin 32 → Int) (B : Fin 32 → Fin 8 → Int)
    (C : Fin 16 → Fin 8 → Int) (i : Fin 16) (j : Fin 8) :
    mmaFourTiles A B C i j = mma A B C i j := by
  unfold mmaFourTiles
  split
  next hi =>
    let u : Fin 8 := ⟨i.val, hi⟩
    have hrow : topRow u = i := Fin.ext rfl
    exact
      (mmaTwoKSlices_eq (m := 8) (a := 16) (b := 16)
        (fun t => A (topRow t)) B (fun t => C (topRow t)) u j).trans
        (congrArg (fun row : Fin 16 => mma A B C row j) hrow)
  next hi =>
    let u : Fin 8 := ⟨i.val - 8, by
      have hib := i.isLt
      omega⟩
    have hrow : bottomRow u = i := by
      apply Fin.ext
      change 8 + (i.val - 8) = i.val
      omega
    exact
      (mmaTwoKSlices_eq (m := 8) (a := 16) (b := 16)
        (fun t => A (bottomRow t)) B (fun t => C (bottomRow t)) u j).trans
        (congrArg (fun row : Fin 16 => mma A B C row j) hrow)

theorem T29_turing_sm75_k_split_mma_equiv :
    (∀ (acc : Int) (a1 a2 b1 b2 : List Int), a1.length = b1.length →
      acc + dotI (a1 ++ a2) (b1 ++ b2) =
        (acc + dotI a1 b1) + dotI a2 b2) ∧
    (∀ (A : Fin 16 → Fin 16 → Int) (B : Fin 16 → Fin 8 → Int)
      (C : Fin 16 → Fin 8 → Int) (i : Fin 16) (j : Fin 8),
      mmaTwoKSlices (a := 8) (b := 8) A B C i j = mma A B C i j) := by
  constructor
  · intro acc a1 a2 b1 b2 h
    rw [dotI_append_split a1 a2 b1 b2 h, Int.add_assoc]
  · intro A B C i j
    exact mmaTwoKSlices_eq (a := 8) (b := 8) A B C i j

private theorem matchedEndpoint (m_pos m_neg e : List Int)
    (hp : m_pos.length = e.length) (hn : m_neg.length = e.length) :
    vecSub (vecAdd m_pos e) (vecAdd m_neg e) = vecSub m_pos m_neg := by
  induction e generalizing m_pos m_neg with
  | nil =>
      cases m_pos <;> cases m_neg <;> rfl
  | cons z zs ih =>
      cases m_pos with
      | nil => simp only [List.length_nil, List.length_cons] at hp <;> omega
      | cons x xs =>
          cases m_neg with
          | nil => simp only [List.length_nil, List.length_cons] at hn <;> omega
          | cons y ys =>
              have hpt : xs.length = zs.length := by
                simp only [List.length_cons] at hp
                omega
              have hnt : ys.length = zs.length := by
                simp only [List.length_cons] at hn
                omega
              have hd : (x + z) + (-1) * (y + z) = x + (-1) * y := by
                omega
              change
                ((x + z) + (-1) * (y + z)) ::
                    vecSub (vecAdd xs zs) (vecAdd ys zs) =
                  (x + (-1) * y) :: vecSub xs ys
              rw [hd, ih xs ys hpt hnt]

theorem dotI_sub_right (xs ys zs : List Int) :
    dotI xs (vecSub ys zs) = dotI xs ys - dotI xs zs := by
  simp only [vecSub, dotI_add_right, dotI_smul_right]
  omega

def projOrth (q v : List Int) : List Int :=
  vecSub (vecScale (dotI q q) v) (vecScale (dotI q v) q)

theorem dotI_projOrth (q v : List Int) : dotI q (projOrth q v) = 0 := by
  simp only [projOrth, dotI_sub_right, dotI_smul_right,
    Int.mul_comm (dotI q q) (dotI q v), Int.sub_self]

theorem T30_deep_ci_v5_matched_endpoint_and_dual_proj :
    (∀ (m_pos m_neg e : List Int),
      m_pos.length = e.length → m_neg.length = e.length →
      vecSub (vecAdd m_pos e) (vecAdd m_neg e) = vecSub m_pos m_neg) ∧
    (∀ (q v : List Int) (B : List Int → List Int),
      dotI q (projOrth q v) = 0 →
      dotI q (projOrth q (B (projOrth q v))) = 0) := by
  constructor
  · exact matchedEndpoint
  · intro q v B _
    exact dotI_projOrth q (B (projOrth q v))

private theorem dotI_scale_pair (a b : Int) (u v : List Int) :
    dotI (vecScale a u) (vecScale b v) = a * (b * dotI u v) := by
  rw [dotI_smul_left, dotI_smul_right]

private theorem norm_vecAdd_orth (u v : List Int) (h : dotI u v = 0) :
    dotI (vecAdd u v) (vecAdd u v) = dotI u u + dotI v v := by
  have hvu : dotI v u = 0 := (dotI_comm v u).trans h
  simp only [dotI_add_left, dotI_add_right, h, hvu, Int.zero_add, Int.add_zero]

theorem T31_wb32_constrained_spherical_rotation_invariants
    (x_perp r q : List Int) (c s R : Int)
    (_hLenR : x_perp.length = r.length) (_hLenQ : x_perp.length = q.length)
    (hxr : dotI x_perp r = 0) (hxq : dotI x_perp q = 0)
    (hrq : dotI r q = 0) (hrr : dotI r r = dotI q q)
    (hpy : c * c + s * s = R * R) :
    let h_orig := vecAdd (vecScale R x_perp) (vecScale R r)
    let h_rot := vecAdd (vecScale R x_perp) (vecAdd (vecScale c r) (vecScale s q))
    dotI h_rot h_rot = dotI h_orig h_orig ∧
      (∀ p : List Int, dotI p r = 0 → dotI p q = 0 →
        dotI p h_rot = dotI p h_orig) := by
  let X := vecScale R x_perp
  let U := vecScale R r
  let V := vecScale c r
  let W := vecScale s q
  change
    dotI (vecAdd X (vecAdd V W)) (vecAdd X (vecAdd V W)) =
      dotI (vecAdd X U) (vecAdd X U) ∧
      (∀ p : List Int, dotI p r = 0 → dotI p q = 0 →
        dotI p (vecAdd X (vecAdd V W)) = dotI p (vecAdd X U))
  have hXU : dotI X U = 0 := by
    simp only [X, U, dotI_scale_pair, hxr, Int.mul_zero]
  have hXV : dotI X V = 0 := by
    simp only [X, V, dotI_scale_pair, hxr, Int.mul_zero]
  have hXW : dotI X W = 0 := by
    simp only [X, W, dotI_scale_pair, hxq, Int.mul_zero]
  have hVW : dotI V W = 0 := by
    simp only [V, W, dotI_scale_pair, hrq, Int.mul_zero]
  have hXVW : dotI X (vecAdd V W) = 0 := by
    simp only [dotI_add_right, hXV, hXW, Int.add_zero]
  have hn : dotI V V + dotI W W = dotI U U := by
    calc
      dotI V V + dotI W W = c * (c * dotI r r) + s * (s * dotI r r) := by
        simp only [V, W, dotI_scale_pair, ← hrr]
      _ = (c * c + s * s) * dotI r r := by
        simp only [Int.add_mul, Int.mul_assoc]
      _ = R * (R * dotI r r) := by rw [hpy, Int.mul_assoc]
      _ = dotI U U := by simp only [U, dotI_scale_pair]
  constructor
  · calc
      dotI (vecAdd X (vecAdd V W)) (vecAdd X (vecAdd V W)) =
          dotI X X + dotI (vecAdd V W) (vecAdd V W) :=
        norm_vecAdd_orth X (vecAdd V W) hXVW
      _ = dotI X X + (dotI V V + dotI W W) := by
        rw [norm_vecAdd_orth V W hVW]
      _ = dotI X X + dotI U U := by rw [hn]
      _ = dotI (vecAdd X U) (vecAdd X U) := (norm_vecAdd_orth X U hXU).symm
  · intro p hpr hpq
    simp only [dotI_add_right, U, V, W, dotI_smul_right, hpr, hpq,
      Int.mul_zero, Int.add_zero]

/-- The `len` consecutive logical steps starting at `base`. -/
def stepSpan : Nat → Nat → List Nat
  | _, 0 => []
  | base, len + 1 => base :: stepSpan (base + 1) len

private theorem stepSpan_append (base n m : Nat) :
    stepSpan base (n + m) =
      stepSpan base n ++ stepSpan (base + n) m := by
  induction n generalizing base with
  | zero => simp [stepSpan]
  | succ n ih =>
      rw [show (n + 1) + m = (n + m) + 1 by omega]
      change base :: stepSpan (base + 1) (n + m) =
        base :: (stepSpan (base + 1) n ++ stepSpan (base + (n + 1)) m)
      have hb : base + 1 + n = base + (n + 1) := by omega
      simpa only [hb] using congrArg (List.cons base) (ih (base + 1))

private theorem stepSpan_zero_eq_range (n : Nat) :
    stepSpan 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        stepSpan 0 (n + 1) = stepSpan 0 n ++ [n] := by
          simpa only [stepSpan, Nat.zero_add] using stepSpan_append 0 n 1
        _ = List.range n ++ [n] := by rw [ih]
        _ = List.range (n + 1) := by rw [List.range_succ]

/-- Emit each batch's committed steps, then advance by its accepted count. -/
def emitCommitted : Nat → List Nat → List Nat
  | _, [] => []
  | base, a :: batches =>
      stepSpan base a ++ emitCommitted (base + a) batches

private theorem emitCommitted_eq_span (base : Nat) (batches : List Nat) :
    emitCommitted base batches = stepSpan base batches.sum := by
  induction batches generalizing base with
  | nil => simp [emitCommitted, stepSpan]
  | cons a batches ih =>
      simpa only [emitCommitted, List.sum_cons, ih (base + a)] using
        (stepSpan_append base a batches.sum).symm

theorem T32_dflash2_committed_step_partition_invariance (batches : List Nat) :
    emitCommitted 0 batches = List.range batches.sum := by
  calc
    emitCommitted 0 batches = stepSpan 0 batches.sum := emitCommitted_eq_span 0 batches
    _ = List.range batches.sum := stepSpan_zero_eq_range batches.sum

end WBLangV12_7_T28_T32

#print axioms WBLangV12_7_T28_T32.T28_turing_sm75_int8_mma_4x_equiv
#print axioms WBLangV12_7_T28_T32.T29_turing_sm75_k_split_mma_equiv
#print axioms WBLangV12_7_T28_T32.T30_deep_ci_v5_matched_endpoint_and_dual_proj
#print axioms WBLangV12_7_T28_T32.T31_wb32_constrained_spherical_rotation_invariants
#print axioms WBLangV12_7_T28_T32.T32_dflash2_committed_step_partition_invariance
