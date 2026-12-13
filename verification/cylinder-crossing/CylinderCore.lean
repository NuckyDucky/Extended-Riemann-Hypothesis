import CylinderContrast

/-!
# The remaining case for the integer obstruction

The width and rank requirements are necessary even for a fit with
arbitrary real coefficients and a separate modular correction at each
input. A uniform short relation is now needed only for lists meeting
all three requirements.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C : ℕ}

def FitsAt (t : Fin r → Term w) (Q : ℤ) : Prop :=
  ∃ b : Fin r → ℝ, ∀ x, ∃ z : ℤ,
    |(target x : ℝ) - ∑ j, b j * (read (t j) x : ℝ) - Q * (z : ℝ)| ≤ (Q : ℝ)⁻¹

theorem excludes {t : Fin r → Term w} (test : Separates C t)
    {Q : ℤ} (large : 2^((4+C)*w) < Q) : ¬ FitsAt t Q := by
  obtain ⟨f,hf,hz,ne⟩ := test
  rintro ⟨b,approx⟩
  refine ne (detect target (fun j => read (t j)) f b Q ?_ ?_ hz approx)
  · intro x
    unfold target
    split <;> norm_num
  · refine lt_of_le_of_lt (sum_le_sum (fun i _ => hf i)) ?_
    rw [sum_const, card_univ, card_quad, nsmul_eq_mul]
    push_cast
    rw [← pow_add,← add_mul]
    exact large

theorem rank_bound (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (a : Label w) (R : ℕ) (ranks : ∀ j, cost (t j) a ≤ R)
    {Q : ℤ} (large : 2^(10*w) < Q) (fit : FitsAt t Q) :
    2^w < 2*r*R := by
  exact lt_of_not_ge fun few => excludes (exponential hw t ht a R ranks few) large fit

theorem contrast_bound (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (g h : Label w → ℤ) (hg : ∀ a, |g a| ≤ 1) (hh : ∀ a, |h a| ≤ 1)
    (live : tr (outer g h) ≠ 0) (R : ℕ) (ranks : ∀ j, weight (t j) g h ≤ R)
    {Q : ℤ} (large : 2^(22*w) < Q) (fit : FitsAt t Q) :
    2^w < 2*r*R := by
  exact lt_of_not_ge fun few =>
    excludes (exponential_contrast hw t ht g h hg hh live R ranks few) large fit

structure Dense (t : Fin r → Term w) : Prop where
  widths : Full t
  products : ∀ g h : Label w → ℤ, (∀ a, |g a| ≤ 1) → (∀ a, |h a| ≤ 1) →
    tr (outer g h) ≠ 0 → 2^w < 2 * ∑ j, weight (t j) g h
  columns : ∀ F : Pair w → ℤ, (∀ p, |F p| ≤ 1) → tr F ≠ 0 →
    2^w < 2 * dim (joint t F)

theorem dense (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hn : ¬ Separates 24 t) : Dense t := by
  refine ⟨full hw t ht (fun h => hn (larger h (by decide))),?_,?_⟩
  · intro g h hg hh live
    exact lt_of_not_ge fun low => hn (larger (contrast hw t ht g h hg hh live low) (by decide))
  · intro F size live
    exact lt_of_not_ge fun low =>
      hn (project (B := 0) hw t ht F (by simpa using size) live low)

theorem dense_cylinder (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    {l : ℕ} (code : Label w → CylinderWire.Word l) (inj : Function.Injective code)
    (b : Fin r → ℝ) (Q : ℤ) (large : 2^(28*w) < Q)
    (approx : ∀ a x c d, ∃ z : ℤ,
      |CylinderWire.crossing (code a) (code x) (code c) (code d) -
       ∑ j, b j * (↑(CylinderShop.top (t j) a x * CylinderShop.bottom (t j) c d).trace : ℝ)
       - Q * (z : ℝ)| ≤ (Q : ℝ)⁻¹) :
    Dense t := by
  apply dense hw t ht
  intro h
  apply excludes h large
  refine ⟨b,?_⟩
  rintro ⟨⟨a,x⟩,c,d⟩
  simpa only [read,target,CylinderShop.around,CylinderWire.crossing_eq,inj.eq_iff,
    Int.cast_ite,Int.cast_one,Int.cast_zero] using approx a x c d

def Core : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Binary (t j)) → Dense t → Separates C t

theorem core_iff_separation : Core ↔ Separation := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    refine ⟨max 24 C,D,hD,?_⟩
    apply (late.and_eventually (eventually_gt_atTop 0)).mono
    intro w h r t hr ht
    by_cases test : Separates 24 t
    · exact larger test (le_max_left _ _)
    · exact larger (h.1 r t hr ht (dense h.2 t ht test)) (le_max_right _ _)
  · rintro ⟨C,D,hD,late⟩
    exact ⟨C,D,hD,late.mono fun _ h r t hr ht _ => h r t hr ht⟩

theorem core_iff : Core ↔ RootedPrice.Obstruction :=
  core_iff_separation.trans equivalence

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.excludes
#print axioms FieldTarget.CylinderTest.rank_bound
#print axioms FieldTarget.CylinderTest.contrast_bound
#print axioms FieldTarget.CylinderTest.dense
#print axioms FieldTarget.CylinderTest.dense_cylinder
#print axioms FieldTarget.CylinderTest.core_iff_separation
#print axioms FieldTarget.CylinderTest.core_iff
