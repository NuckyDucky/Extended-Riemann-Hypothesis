import SpireTower
import PaintedOrientedCap
import DeterminantPaintedExact

/-!
# ERH through a single signed two-by-two estimate on the cylinder

The supplier and receiver are separate. The receiver takes a bound at
one exact precision for just one painting. The supplier returns the same
dilation for every painting. It uses the rebuilt comparison at the actual
degree-24 field. The relative comparison is also needed below this field
and for larger Galois extensions.
-/
namespace FieldTarget.PrimePairs.CylinderERH

open Filter Topology NumberField MinimalCompositum PrimeHorn
open CylinderBand CylinderBand.Twelve TurnReading RelativeSelector
open ArtinPrimitiveRootsConjecture SuperZeta.Moments
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
noncomputable section

local instance (priority := 5000) : DecidableEq (Fin 2) := instDecidableEqFin 2

variable {q : ℕ} {A : ScaleParams}

def Small (P : PlaceChoices) (s : Scale q A) (t : ℝ) : Prop :=
  Real.log ((twoTable P s t (exactN s)).det : ℝ) < exactN s * threshold s

theorem small_iff (P : PlaceChoices) (s : Scale q A) {t : ℝ} (ht : t ∈ s.H.carrier) :
    Small P s t ↔ ∃ n, Witness (density P) s t n := by
  rw [← exact_finite_iff P s ht, twoTable_iff P s ht, and_iff_right (exactN_pos s)]
  rfl

/-- Equality at the threshold also obstructs a pass. -/
theorem reverse (P : PlaceChoices) (s : Scale q A) (g : Turn) :
    s.Excess g.val⁻¹ ↔ ∀ t ∈ s.H.carrier, ¬ Small P s t := by
  rw [obstruction P s g]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [small_iff P s ht,not_exists]

def Bound (q : ℕ) : Prop :=
  ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
    ∃ t ∈ s.H.carrier, ∀ P : PlaceChoices, Small P s t

theorem of_observed {V : Idx → ℂ} (hv : SpireReader.Correct V) (P : PlaceChoices)
    (h : SpireReader.ObservedCap (SpireReader.observedDensity V P) q) : Bound q := by
  intro A
  filter_upwards [SpireReader.det_of_rank h A] with s hs
  obtain ⟨t,ht,n,hn⟩ := hs
  refine ⟨t,ht,fun P' => (small_iff P' s ht).mpr ⟨n,?_⟩⟩
  rwa [SpireReader.independent hv P P'] at hn

theorem estimate : ∃ q : ℕ, q.Prime ∧ Bound q := by
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨q,hq,h⟩ := SpireReader.calibrated_rank SpireReader.neutral_exists hw
  obtain ⟨N,hv,hr⟩ := (h (fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨q,hq,of_observed hv P (hr P)⟩

theorem upper_of_small (P : PlaceChoices) (hq : q.Prime)
    (h : ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
      ∃ t ∈ s.H.carrier, Small P s t) : DedekindZetaRH Upper := by
  apply PaintedTower.upper_of_det P hq
  intro A
  filter_upwards [h A] with s hs
  obtain ⟨t,ht,hb⟩ := hs
  exact ⟨t, ht, (small_iff P s ht).mp hb⟩

theorem upper : DedekindZetaRH Upper := by
  obtain ⟨q,hq,h⟩ := estimate
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  apply upper_of_small P hq
  intro A
  filter_upwards [h A] with s hs
  obtain ⟨t,ht,hb⟩ := hs
  exact ⟨t,ht,hb P⟩

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  PaintedTower.supplied_of_upper upper

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

theorem strip (F : Type) [Field F] [NumberField F] {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z {1}ᶜ)
    (he : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta F s)
    {s : ℂ} (hp : 0 < s.re) (hu : s.re < 1) (hz : Z s = 0) :
    s.re = 1 / 2 :=
  NinthPass.supplied_erh_iff_all_field_rh.mp supplied_erh F Z ⟨hZ,he⟩ s hp hu hz

end
end FieldTarget.PrimePairs.CylinderERH

#print axioms FieldTarget.PrimePairs.CylinderERH.small_iff
#print axioms FieldTarget.PrimePairs.CylinderERH.reverse
#print axioms FieldTarget.PrimePairs.CylinderERH.of_observed
#print axioms FieldTarget.PrimePairs.CylinderERH.estimate
#print axioms FieldTarget.PrimePairs.CylinderERH.upper_of_small
#print axioms FieldTarget.PrimePairs.CylinderERH.upper
#print axioms FieldTarget.PrimePairs.CylinderERH.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderERH.entire
#print axioms FieldTarget.PrimePairs.CylinderERH.strip
