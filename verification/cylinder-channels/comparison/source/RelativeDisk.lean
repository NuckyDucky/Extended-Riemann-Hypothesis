import RelativeSelect
import FixedDottieTwoTest

/-! # A local relative selector with finite disk witnesses

The lower field is certified on the chosen disk. On the real interval the
only comparison used is the inequality between the two orders per degree.
A failed disk here means that no choice of finite witness passes.
-/

namespace FieldTarget.PrimePairs.RelativeSelector

open Filter NumberField Metric ArtinPrimitiveRootsConjecture
open FieldTarget.FixedDottieMesh
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

def TwoPass (L : Type) [Field L] [NumberField L] (a : Address) : Prop :=
  ∃ (d : ℕ) (b : Fin d → ℚ × ℚ) (m : ℕ), d ≤ m ∧ twoScore L a b m m < 1

theorem continuation_dedekind {F : ℂ → ℂ} (hF : IsContinuation k F) :
    IsDedekindZeta k (meromorphicZeta F) :=
  ⟨fun _ hs => (hF.analyticAt hs).differentiableAt.differentiableWithinAt,
    fun _ hs => hF.meromorphicZeta_eq hs⟩

theorem disk_strip {a : Address} {z : ℂ} (hz : z ∈ closedBall (point a) (size a)) :
    1/2 < z.re ∧ z.re < 1 := by
  obtain ⟨hl, hu⟩ := outer_strip a (closedBall_subset_closedBall (size_lt_outer a).le hz)
  exact ⟨hl, by linarith only [hu]⟩

theorem order_zero_iff_reading {F : ℂ → ℂ} (hF : IsContinuation k F)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) :
    orderPerDegree k F z = 0 ↔ mixedThetaCompletedReading k z ≠ 0 := by
  have h₁ : z ≠ 1 := by rintro rfl; simp at hu
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  rw [ne_eq, mixedThetaCompletedReading_zero_iff k z hl hu,
    continuation_eq_off_one (mixedThetaContinuation_isDedekind k) (continuation_dedekind hF) h₁]
  simp [orderPerDegree, hd, WithTop.untop₀_eq_zero, hF.order_ne_top,
    (hF.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff]

theorem twoPass_iff_orders {F : ℂ → ℂ} (hF : IsContinuation k F) (a : Address) :
    TwoPass k a ↔ ∀ z ∈ closedBall (point a) (size a), orderPerDegree k F z = 0 := by
  rw [TwoPass, ← nonzero_iff_two_moments k a]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  obtain ⟨hl, hu⟩ := disk_strip hz
  exact (order_zero_iff_reading hF (by linarith only [hl]) hu).symm

variable [IsGalois ℚ K] (i : k →+* K)

section
variable [Fintype Gal(K/ℚ)] [Fintype (Layer i)]
  {r : Gal(K/ℚ) → ℂ → ℂ}
  (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
  {f F : ℂ → ℂ} (hf : IsContinuation K f) (hF : IsContinuation k F)
  {a : Address} (hbase : TwoPass k a)
include hr hf hF hbase

theorem layer_on_disk {z : ℂ} (hz : z ∈ closedBall (point a) (size a)) :
    (∑ g : Layer i, r g.val z) = orderPerDegree K f z := by
  rw [layer_difference i hr hf hF (disk_strip hz).1,
    (twoPass_iff_orders hF a).mp hbase z hz, sub_zero]

theorem layer_disk_iff :
    (∀ z ∈ closedBall (point a) (size a), (∑ g : Layer i, r g.val z) = 0) ↔ TwoPass K a := by
  rw [twoPass_iff_orders hf]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [layer_on_disk i hr hf hF hbase hz]

/-- A nonzero layer sum somewhere on the disk detects precisely the absence
of an upper-field witness, provided the lower field has one there. -/
theorem layer_disk_detects :
    (∃ z ∈ closedBall (point a) (size a), (∑ g : Layer i, r g.val z) ≠ 0) ↔ ¬ TwoPass K a := by
  rw [← layer_disk_iff i hr hf hF hbase]
  push Not
  rfl

end

/-- The real order inequality is the exact sign input needed by the selector. -/
theorem disk_excess (ha : FrobAnalytic K) {f F : ℂ → ℂ}
    (hf : IsContinuation K f) (hF : IsContinuation k F)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 →
      (orderPerDegree k F x).re ≤ (orderPerDegree K f x).re)
    {a : Address} (hbase : TwoPass k a) (hmiss : ¬ TwoPass K a) (q : ℕ) (hq : 1 < q) :
    ∃ g : Layer i, ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess g.val⁻¹ := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let : Fintype (Layer i) := Fintype.ofFinite (Layer i)
  choose r hr using ha
  obtain ⟨z, hz, hne⟩ := (layer_disk_detects i hr hf hF hbase).mpr hmiss
  obtain ⟨hl, hu⟩ := disk_strip hz
  apply signal (fun g : Layer i => g.val) (r := fun g => r g.val)
    (fun g => hr _) _ hl hu _ q hq
  · intro x hx hx'
    rw [layer_difference i hr hf hF (z := (x : ℂ)) hx, Complex.sub_re]
    exact sub_nonneg.mpr (hreal x hx hx')
  · by_contra! hall
    exact hne (Finset.sum_eq_zero fun g _ => hall g)

end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.continuation_dedekind
#print axioms FieldTarget.PrimePairs.RelativeSelector.disk_strip
#print axioms FieldTarget.PrimePairs.RelativeSelector.order_zero_iff_reading
#print axioms FieldTarget.PrimePairs.RelativeSelector.twoPass_iff_orders
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_on_disk
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_disk_iff
#print axioms FieldTarget.PrimePairs.RelativeSelector.layer_disk_detects
#print axioms FieldTarget.PrimePairs.RelativeSelector.disk_excess
