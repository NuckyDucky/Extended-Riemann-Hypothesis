import CylinderTertiary
import TertiaryWindow

/-! The radial product reads the signed score of the actual field pair.
The labelling of the positive weights is free. It cannot change this product. -/
namespace FieldTarget.PrimePairs.TertiaryBridge
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset LiuStepFive
open TwistPaint.Tertiary TertiaryWindow
open scoped Classical
noncomputable section

def posA (tag : ℕ → Bool) (a : ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ shell m, if tag p then max (a p) 0 else 0
def posB (tag : ℕ → Bool) (a : ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ shell m, if tag p then 0 else max (a p) 0
def halfLoss (a : ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ shell m, max (-a p) 0 / 2

theorem split_score (tag : ℕ → Bool) (a : ℕ → ℝ) (m : ℕ) :
    posA tag a m + posB tag a m - 2*halfLoss a m = score a m := by
  unfold posA posB halfLoss score
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : max (a p) 0 - max (-a p) 0 = a p := by
    rcases le_total (a p) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  split <;> linarith only [h]

def readout (tag : ℕ → Bool) (a : ℕ → ℝ) (t : ℝ) (m : ℕ) :=
  u t (posA tag a m) (posB tag a m) (halfLoss a m) *
  v t (posA tag a m) (posB tag a m) (halfLoss a m)

theorem readout_eq (tag : ℕ → Bool) (a : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    readout tag a t m = Real.exp (t * score a m) := by
  rw [readout,(two_radii _ _ _ _).1,split_score]

theorem readout_relabel (tag tag' : ℕ → Bool) (a : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    readout tag a t m = readout tag' a t m := by
  rw [readout_eq,readout_eq]

theorem reciprocal (tag : ℕ → Bool) (a : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    readout tag a t m * w t (posA tag a m) (posB tag a m) (halfLoss a m) = 1 :=
  unit_volume _ _ _ _

theorem readout_area (tag : ℕ → Bool) (a : ℕ → ℝ) {U V s b : ℝ}
    (hu : 0 ≤ U) (hv : U ≤ V) (hs : 0 < s)
    (h : moment U V (fun m => readout tag a (tilt s U V m) m) ≤ (V-U)*Real.exp b) :
    s * positiveAreaCellSum (score a) (1/2) U V ≤ (V-U)*b := by
  exact area_by_moment _ _ hs hu hv (fun m _ => (readout_eq tag a (tilt s U V m) m).ge) h

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem tau_reading (tag : ℕ → Bool) (t : ℝ) (m : ℕ) :
    readout tag (weight K L) t m = Real.exp (t*tauCell (primeMarks K L) m) := by
  rw [readout_eq,tauCell_eq]

theorem large_forces_liu (tag : ℕ → Bool) (t : ℝ) (ht : 0 < t) (m : ℕ) (d : ℝ)
    (h : Real.exp (t*(d * Real.log m)) < readout tag (weight K L) t m) :
    ∃ k < m, d < (Module.finrank ℚ K : ℝ)*splitCellSuffixCount K m k -
      (Module.finrank ℚ L : ℝ)*splitCellSuffixCount L m k := by
  rw [tau_reading,Real.exp_lt_exp] at h
  exact tauCell_high_suffix K L m d (lt_of_mul_lt_mul_left h ht.le)

def LiftBudget (tag : ℕ → Bool) (a : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    let V := (1+δ)*U
    let s := Real.exp (-(κ/2*U))
    moment U V (fun m => readout tag a (tilt s U V m) m) ≤ (V-U)*Real.exp 1

theorem lift_iff_moment (tag : ℕ → Bool) (a : ℕ → ℝ) :
    LiftBudget tag a ↔ SmallMoments (score a) := by
  unfold LiftBudget SmallMoments
  simp only [readout_eq]

theorem supplied_erh_of_lift
    (h : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] M) →
      ∃ tag, LiftBudget tag (weight (base M) M)) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_of_small_moments
  intro M _ _ _ root inc
  obtain ⟨tag,hb⟩ := h M root inc
  exact (lift_iff_moment tag _).mp hb

end
end FieldTarget.PrimePairs.TertiaryBridge

#print axioms FieldTarget.PrimePairs.TertiaryBridge.split_score
#print axioms FieldTarget.PrimePairs.TertiaryBridge.readout_eq
#print axioms FieldTarget.PrimePairs.TertiaryBridge.readout_relabel
#print axioms FieldTarget.PrimePairs.TertiaryBridge.reciprocal
#print axioms FieldTarget.PrimePairs.TertiaryBridge.readout_area
#print axioms FieldTarget.PrimePairs.TertiaryBridge.tau_reading
#print axioms FieldTarget.PrimePairs.TertiaryBridge.large_forces_liu
#print axioms FieldTarget.PrimePairs.TertiaryBridge.lift_iff_moment
#print axioms FieldTarget.PrimePairs.TertiaryBridge.supplied_erh_of_lift
