import Init

namespace V12_7

abbrev Vec (n : Nat) := Fin n → Int

def add {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i
def sub {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i
def scale {n : Nat} (c : Int) (x : Vec n) : Vec n := fun i => c * x i
def zero (n : Nat) : Vec n := fun _ => 0

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i => f i.succ)

def dot {n : Nat} (x y : Vec n) : Int :=
  finSum n (fun i => x i * y i)

private theorem finSum_add (n : Nat) :
    ∀ (f g : Fin n → Int),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
      intro _ _
      rfl
  | succ n ih =>
      intro f g
      change
        (f 0 + g 0) + finSum n (fun i => f i.succ + g i.succ) =
          (f 0 + finSum n (fun i => f i.succ)) +
            (g 0 + finSum n (fun i => g i.succ))
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      omega

private theorem finSum_mul_left (n : Nat) (c : Int) :
    ∀ (f : Fin n → Int), finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
      intro _
      change 0 = c * 0
      exact (Int.mul_zero c).symm
  | succ n ih =>
      intro f
      change
        c * f 0 + finSum n (fun i => c * f i.succ) =
          c * (f 0 + finSum n (fun i => f i.succ))
      rw [ih (fun i => f i.succ), Int.mul_add]

private theorem finSum_zero (n : Nat) :
    finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change 0 + finSum n (fun _ => 0) = 0
      exact (Int.zero_add _).trans ih

private theorem dot_add {n : Nat} (v x y : Vec n) :
    dot v (add x y) = dot v x + dot v y := by
  simpa only [dot, add, Int.mul_add] using
    (finSum_add n (fun i => v i * x i) (fun i => v i * y i))

private theorem dot_scale {n : Nat} (v x : Vec n) (c : Int) :
    dot v (scale c x) = c * dot v x := by
  change
    finSum n (fun i => v i * (c * x i)) =
      c * finSum n (fun i => v i * x i)
  have hSwap : (fun i : Fin n => v i * (c * x i)) =
      (fun i : Fin n => c * (v i * x i)) := by
    funext i
    calc
      v i * (c * x i) = (v i * c) * x i := (Int.mul_assoc _ _ _).symm
      _ = (c * v i) * x i :=
        congrArg (fun a : Int => a * x i) (Int.mul_comm (v i) c)
      _ = c * (v i * x i) := Int.mul_assoc _ _ _
  exact (congrArg (finSum n) hSwap).trans
    (finSum_mul_left n c (fun i => v i * x i))

theorem T17_context_invariant_nullspace_projection {n : Nat}
    (v dc h : Vec n) (c : Int) (hOrth : dot v dc = 0) :
    dot v (add h (scale c dc)) = dot v h := by
  rw [dot_add, dot_scale, hOrth, Int.mul_zero, Int.add_zero]

/-- Cancellation only needs additivity of the projector and annihilation of the echo. -/
theorem T18_token_echo_cancellation {n m : Nat}
    (sRef sNeu e : Vec n) (P : Vec n → Vec m)
    (hAdd : ∀ x y : Vec n, P (add x y) = add (P x) (P y))
    (hEcho : P e = zero m) :
    sub (add sRef e) (add sNeu e) = sub sRef sNeu ∧
      (∀ s : Vec n, P (add s e) = P s) := by
  constructor
  · funext i
    change (sRef i + e i) - (sNeu i + e i) = sRef i - sNeu i
    omega
  · intro s
    calc
      P (add s e) = add (P s) (P e) := hAdd s e
      _ = add (P s) (zero m) := congrArg (add (P s)) hEcho
      _ = P s := by
        funext i
        exact Int.add_zero (P s i)

/-- `m 0` is the common baseline with no unsteered late layers.
    `m 4` is the margin after the four unsteered layers from L36 to L39. -/
theorem T19_deep_band_reversion_bound
    (m : Nat → Int) (gAtt : Int) (hGravity : 0 < gAtt)
    (hStep : ∀ t : Nat, m (t + 1) ≤ m t - gAtt) :
    m 4 ≤ m 0 - 4 * gAtt ∧ m 4 < m 0 := by
  have h01 : m 1 ≤ m 0 - gAtt := hStep 0
  have h12 : m 2 ≤ m 1 - gAtt := hStep 1
  have h23 : m 3 ≤ m 2 - gAtt := hStep 2
  have h34 : m 4 ≤ m 3 - gAtt := hStep 3
  constructor <;> omega

def prune2D (orbitSim novelty tauOrb tauNov : Int) : Bool :=
  decide (tauOrb ≤ orbitSim ∧ novelty < tauNov)

def prune1D (orbitSim tauOrb : Int) : Bool :=
  decide (tauOrb ≤ orbitSim)

theorem T20_two_dim_pruning_zero_false_prune
    (orbitSim novelty tauOrb tauNov : Int) (hProgress : tauNov ≤ novelty) :
    prune2D orbitSim novelty tauOrb tauNov = false ∧
      (tauOrb ≤ orbitSim → prune1D orbitSim tauOrb = true) := by
  have hNotLow : ¬ (novelty < tauNov) := by omega
  constructor
  · simp [prune2D, hNotLow]
  · intro hHigh
    simp [prune1D, hHigh]

/-
Already-solved items remain solved. Every rerun of a stalled item has the
same recovery probability r_s / d in both allocations, with 0 < r_s ≤ d.
For n = ok + stalled, uniform allocation of k reruns has expected stalled
hits k * stalled / n. Telemetry hits `hits` stalled items in the same budget,
with hits = k if it selects only stalls. Both definitions scale the expected
solved count by n * d, so neither definition performs integer division.
-/
def telemetryScaledSolved (ok stalled hits r_s d : Nat) : Nat :=
  (ok + stalled) * (d * ok) + r_s * ((ok + stalled) * hits)

def blindScaledSolved (ok stalled k r_s d : Nat) : Nat :=
  (ok + stalled) * (d * ok) + r_s * (k * stalled)

/-- For positive population and budget, `hPrecision` is the cross-multiplied
    statement that telemetry precision exceeds the base failure rate. -/
theorem T21_pure_wb_regime_switching_dominance
    (ok_p1 fail_p1 k hits r_s d : Nat) (hRecovery : 0 < r_s)
    (hPrecision : k * fail_p1 < (ok_p1 + fail_p1) * hits) :
    blindScaledSolved ok_p1 fail_p1 k r_s d <
      telemetryScaledSolved ok_p1 fail_p1 hits r_s d := by
  have hGain : r_s * (k * fail_p1) < r_s * ((ok_p1 + fail_p1) * hits) := by
    apply Nat.mul_lt_mul_of_pos_left <;> assumption
  unfold blindScaledSolved telemetryScaledSolved
  exact Nat.add_lt_add_left hGain _

def delta {n r : Nat} (v u : Fin r → Vec n) (h : Vec n) : Vec n :=
  fun i => finSum r (fun j => dot (v j) h * u j i)

/-- Terminal nulling removes the patch's update at the terminal state.
    This rules out feedback from that update, not loops in the base model.
    A nonzero query update stays nonzero under any terminal-direction shift. -/
theorem T22_terminal_pnull_eliminates_self_loop {n r : Nat}
    (v u : Fin r → Vec n) (hTerm : Vec n)
    (hNull : ∀ j, dot (v j) hTerm = 0) :
    (∀ i, delta v u hTerm i = 0) ∧
      (∀ (q : Vec n) (c : Int), delta v u q ≠ zero n →
        delta v u (add q (scale c hTerm)) ≠ zero n) := by
  constructor
  · intro i
    simpa only [delta, hNull, Int.zero_mul] using (finSum_zero r)
  · intro q c hActive
    have hDot : ∀ j : Fin r,
        dot (v j) (add q (scale c hTerm)) = dot (v j) q :=
      fun j => T17_context_invariant_nullspace_projection (v j) hTerm q c (hNull j)
    have hSame : delta v u (add q (scale c hTerm)) = delta v u q := by
      funext i
      simp only [delta, hDot]
    exact fun hZero => hActive (hSame.symm.trans hZero)

end V12_7

export V12_7 (
  T17_context_invariant_nullspace_projection
  T18_token_echo_cancellation
  T19_deep_band_reversion_bound
  T20_two_dim_pruning_zero_false_prune
  T21_pure_wb_regime_switching_dominance
  T22_terminal_pnull_eliminates_self_loop
)
