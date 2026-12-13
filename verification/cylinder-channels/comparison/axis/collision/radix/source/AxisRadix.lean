import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box

/-!
# A single residue for the two cylinder coordinates

Pack the prefix and suffix before choosing a representative in the field.
The price of forming a sum of two lifted blocks disappears. At the other
end compare the two competing widths by their maximum.

This uses the digit-prime and width API from OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0). The comparison
budgets are those of DigitSum/Estimates and DigitSum/Carry.
-/
namespace FieldTarget.AxisRadix
open Real NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open DigitSum Primes
noncomputable section
variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) {m e : ℕ}

/-- The first coordinate is the low part of the combined cylinder. -/
def join (x : ZMod (Q.q ^ m)) (y : ZMod (Q.q ^ e)) : 𝓞 K :=
  Q.rep (m + e) ((x.val + Q.q ^ m * y.val : ℕ) : ZMod (Q.q ^ (m+e)))

theorem prefix_read (x : ZMod (Q.q ^ m)) (y : ZMod (Q.q ^ e)) :
    Q.red m (join Q x y) = x := by
  rw [← Q.trunc_red (Nat.le_add_right m e), join, Q.red_rep, map_natCast,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem packed_read (x : ZMod (Q.q ^ m)) (y : ZMod (Q.q ^ e)) :
    (Q.red (m+e) (join Q x y)).val = x.val + Q.q ^ m * y.val := by
  have bound : x.val + Q.q ^ m * y.val < Q.q ^ (m + e) := by
    rw [pow_add]
    calc
      _ < Q.q ^ m + Q.q ^ m * y.val := Nat.add_lt_add_right x.val_lt _
      _ = Q.q ^ m * (y.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ y.val_lt
  rw [join, Q.red_rep, ZMod.val_natCast, Nat.mod_eq_of_lt bound]

theorem separate {x x' : ZMod (Q.q ^ m)} {y y' : ZMod (Q.q ^ e)}
    (same : join Q x y = join Q x' y') : x = x' ∧ y = y' := by
  have ex := congrArg (Q.red m) same
  rw [prefix_read, prefix_read] at ex
  subst x'
  refine ⟨rfl, ZMod.val_injective _ ?_⟩
  have h := congrArg (fun a => (Q.red (m+e) a).val) same
  rw [packed_read, packed_read] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Q.prime_q.pos m) (Nat.add_left_cancel h)

theorem width (x : ZMod (Q.q ^ m)) (y : ZMod (Q.q ^ e)) :
    WidthLE (join Q x y) (((m : ℝ) + e) * Q.c + Q.C) := by
  rw [← Nat.cast_add]
  exact Q.width_rep _ _

theorem saving (m : ℕ) :
    ((m : ℝ) + extra m) * Q.c + Q.C + (Q.C + log 2) = outputWidth Q m ∧
    0 < Q.C + log 2 := by
  exact ⟨by unfold outputWidth; ring, add_pos Q.C_pos (log_pos (by norm_num))⟩

/-- Use the larger of the two overheads before dividing by the scale.
Here t is the logarithm of the number of lifted shares. -/
def allowance (t : ℝ) := max 2 (Q.C + t) + Q.C + log 2

theorem allowance_nonneg (t : ℝ) : 0 ≤ allowance Q t := by
  exact add_nonneg (add_nonneg (le_max_of_le_left (by norm_num)) Q.C_pos.le)
    (log_nonneg (by norm_num))

theorem rebate (t : ℝ) (ht : 0 ≤ t) :
    allowance Q t + min 2 (Q.C + t) = 2 + 2*Q.C + t + log 2 ∧
    0 < min 2 (Q.C + t) := by
  refine ⟨?_, lt_min (by norm_num) (add_pos_of_pos_of_nonneg Q.C_pos ht)⟩
  unfold allowance
  rcases le_total 2 (Q.C+t) with h|h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

theorem close_bound {a b : 𝓞 K} (j : ℕ) {u t : ℝ} (hu : 0 ≤ u)
    (ha : WidthLE a (j * Q.c + u + 2))
    (hb : WidthLE b (j * Q.c + Q.C + t)) :
    WidthLE (Q.div j (a-b)) (u + allowance Q t) := by
  apply (Q.width_div j (ha.sub hb)).mono
  unfold allowance
  have hm : max ((j:ℝ) * Q.c + u + 2) (j * Q.c + Q.C + t) ≤
      j * Q.c + u + max 2 (Q.C+t) := by
    apply max_le
    · exact add_le_add le_rfl (le_max_left _ _)
    · linarith only [hu, le_max_right (2:ℝ) (Q.C+t)]
  linarith only [hm]
end
end FieldTarget.AxisRadix

#print axioms FieldTarget.AxisRadix.prefix_read
#print axioms FieldTarget.AxisRadix.packed_read
#print axioms FieldTarget.AxisRadix.separate
#print axioms FieldTarget.AxisRadix.width
#print axioms FieldTarget.AxisRadix.saving
#print axioms FieldTarget.AxisRadix.allowance_nonneg
#print axioms FieldTarget.AxisRadix.rebate
#print axioms FieldTarget.AxisRadix.close_bound
