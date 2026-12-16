import LiuRingLoss
import LiuReturn
import SignedPrimePairRatio

/-! The degree-24 over degree-eight ratio from the original dyadic shell,
rewritten as a lower bound on a loss of squared length. -/
noncomputable section
namespace FieldTarget.RingShell
open Real Finset PrimePairs MinimalCompositum DyadicPrimeWindow
open scoped Classical

def gate (A S B : ℝ) : Prop :=
  S ≤ A-S → 2*A^2/9 - A*√B/72 - B/576 ≤ (A-S)*S

theorem shell_identity (A S : ℝ) :
    576*(2*A^2/9 - (A-S)*S) = (8*A-24*S)^2 + 8*A*(8*A-24*S) := by ring

theorem ratio (A S B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (max (8*A-24*S) 0)^2 ≤ B ↔ gate A S B := by
  have hp := sqrt_nonneg B
  have hr := sq_sqrt hb
  rw [← Real.le_sqrt (le_max_right _ _) hb,max_le_iff, and_iff_left hp]
  unfold gate
  have hid := shell_identity A S
  constructor
  · intro he hg
    have h := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ √B+(8*A-24*S)+8*A by linarith)
    linarith
  · intro hh
    by_contra! h
    have he : S ≤ A-S := by linarith
    have hf := mul_pos (sub_pos.mpr h) (show 0 < (8*A-24*S)+√B+8*A by linarith)
    linarith [hh he]

/-- The relative signal in the cylinder for arbitrary weights, including
the Gaussian ones. A is the base split mass here. -/
theorem cylinder (P : PrimeHorn.PlaceChoices) (s : Finset Nat.Primes) (a : Nat.Primes → ℝ)
    (hg : ∀ p ∈ s, 23 < p.val) (ha : 0 ≤ LiuDifference.splitMass CommutatorField s a)
    {B : ℝ} (hb : 0 ≤ B) :
    (max (LiuReturn.relative P s a) 0)^2 ≤ B ↔
    gate (LiuDifference.splitMass CommutatorField s a) (LiuDifference.splitMass Upper s a) B := by
  rw [LiuReturn.signed_sum P s a hg]
  exact ratio _ _ _ ha hb

def splitLog (F : Type) [Field F] [NumberField F] (m : ℕ) :=
  ∑ p ∈ shell m, if rationalPrimeSplitsCompletely F p then log p else 0

theorem nonneg (F : Type) [Field F] [NumberField F] (m : ℕ) :
    0 ≤ splitLog F m :=
  sum_nonneg fun p _ => by split <;> simp [Real.log_natCast_nonneg p]

abbrev marks := weight CommutatorField Upper

theorem old_score (m : ℕ) :
    score marks m = 8*splitLog CommutatorField m - 24*splitLog Upper m := by
  have h8 : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  rw [score,splitLog,splitLog,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  unfold marks weight degreeMark
  rw [h8,upper_finrank]
  push_cast
  split_ifs <;> ring

theorem old_ratio {C : ℝ} (hc : 0 ≤ C) (m : ℕ) :
    (max (score marks m) 0)^2 ≤ C * diagonal marks m ↔
    gate (splitLog CommutatorField m) (splitLog Upper m) (C*diagonal marks m) := by
  rw [old_score]
  exact ratio _ _ _ (nonneg _ _) (mul_nonneg hc (sum_nonneg fun p _ => sq_nonneg _))

theorem area {C U V : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : U ≤ V)
    (h : ∀ m ∈ cells U V,
      gate (splitLog CommutatorField m) (splitLog Upper m) (C*diagonal marks m)) :
    positiveAreaCellSum (score marks) (1/2) U V ≤ √C * (32 * V) * (V-U) := by
  have h8 : Module.finrank ℚ CommutatorField = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  have ht := ratio_area CommutatorField Upper hc hu hv (fun m hm => (old_ratio hc m).mpr (h m hm))
  norm_num [degreeSum,h8,upper_finrank] at ht
  exact ht

theorem degree24 :
    RingPaint.LossTest Upper ↔ LiuPrime.Test Upper :=
  RingPaint.loss_iff Upper (by rw [upper_finrank];decide)

end FieldTarget.RingShell
end
#print axioms FieldTarget.RingShell.cylinder
#print axioms FieldTarget.RingShell.old_ratio
#print axioms FieldTarget.RingShell.area
#print axioms FieldTarget.RingShell.degree24
