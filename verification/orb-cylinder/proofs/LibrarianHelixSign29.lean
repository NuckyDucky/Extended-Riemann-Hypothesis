import CylinderPairPaint
import EllipseWindow

/-! Two readings of the signed prime mark. No arithmetic identification of the
paint labels with splitting in a number field is assumed in the model lemmas. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.HelixSign29
open S3Windows TurnPulse.Pair
open scoped Classical

/-- The good-prime signed count, with the ramified prime omitted. -/
def mark (p : ℕ) : ℤ :=
  if p.Prime ∧ p ≠ 23 then -(diff p / 2) else 0

theorem raw {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    2 * mark p = reps B p - reps A p := by
  rw [mark,ite_eq_left (And.intro hp h),diff]
  rcases prime_decomposition hp h with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;>
    rw [ha,hb] <;> decide

/-- The signed sample tests nonempty shells. The paint identity selects the
principal shell. In particular the signed sample itself is not the mark. -/
theorem readings {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    mark p = (if 0 < signedSample p then 1 else 0) -
      3 * (if byPaint p = e then 1 else 0) := by
  rw [mark,ite_eq_left (And.intro hp h),signedSample_eq hp,signAt,mass]
  simp only [first_mark hp h,diff]
  rcases prime_decomposition hp h with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;>
    rw [ha,hb] <;> norm_num

theorem sample_iff {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    0 < signedSample p ↔ ¬ quiet p := by
  rw [quiet_iff p hp.pos,signedSample_eq hp,signAt,mass]
  rcases prime_decomposition hp h with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;>
    rw [ha,hb] <;> decide

theorem exceptional :
    mark 23 = 0 ∧ diff 23 = 2 ∧ fieldCoefficient 23 1 = 3 := by
  have ha : reps A 23 = 2 := (corrected_23 0).1
  have hb : reps B 23 = 0 := (corrected_23 0).2
  simp [mark,diff,ha,hb,fieldCoefficient]

/-- Pointwise interface for the quadratic and sextic split predicates.
The two equivalences are external obligations. -/
theorem split_mark {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (Q L : Prop) [Decidable Q] [Decidable L]
    (hq : Q ↔ ¬ quiet p) (hl : L ↔ byPaint p = e) :
    mark p = (if Q then 1 else 0) - 3 * (if L then 1 else 0) := by
  rw [readings hp h]
  simp only [sample_iff hp h,hq,hl]

/-- Exact input shape for any integer good-prime split formula and a separate
zero at 23. No nonprime values are required for the finite window. -/
theorem signed_window (w : ℕ → ℤ) (Q L : ℕ → Prop)
    [DecidablePred Q] [DecidablePred L] (h23 : w 23 = 0)
    (hw : ∀ p : ℕ, p.Prime → p ≠ 23 →
      w p = (if Q p then 1 else 0) - 3 * (if L p then 1 else 0))
    (hq : ∀ p : ℕ, p.Prime → p ≠ 23 → (Q p ↔ ¬ quiet p))
    (hl : ∀ p : ℕ, p.Prime → p ≠ 23 → (L p ↔ byPaint p = e))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (v : ℕ → ℝ) :
    (∑ p ∈ S, (w p : ℝ) * v p) = ∑ p ∈ S, (mark p : ℝ) * v p := by
  apply Finset.sum_congr rfl
  intro p hp
  have he : w p = mark p := by
    by_cases h : p = 23
    · subst p
      exact h23.trans exceptional.1.symm
    have hpr := hs p hp
    exact (hw p hpr h).trans
      (split_mark hpr h (Q p) (L p) (hq p hpr h) (hl p hpr h)).symm
  rw [he]

#print axioms raw
#print axioms readings
#print axioms sample_iff
#print axioms exceptional
#print axioms split_mark
#print axioms signed_window
end FieldTarget.CylinderThesis.Ellipse.HelixSign29
end
