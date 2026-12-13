import CylinderScale
import CylinderSeparation

/-!
# The remaining finite assertion

Lists that leave any aspect ratio uncovered have a direct separating
integer relation. Thus it suffices to treat only the lists that pass
the complete collection of width tests.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r A D : ℕ}

/-- The last condition is entirely integral. The list can have different
rectangle sizes and both orientations can occur at the same width. -/
def Remaining : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Binary (t j)) → Full t → Separates C t

theorem reduce : Remaining ↔ Separation := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    refine ⟨max 6 C,D,hD,?_⟩
    apply (late.and_eventually (eventually_gt_atTop 0)).mono
    intro w h r t hr ht
    by_cases hfull : Full t
    · exact larger (h.1 r t hr ht hfull) (le_max_right _ _)
    · have hsep : Separates 6 t :=
        of_not_not fun hn => hfull (full h.2 t ht hn)
      exact larger hsep (le_max_left _ _)
  · rintro ⟨C,D,hD,late⟩
    exact ⟨C,D,hD,late.mono fun _ h r t hr ht _ => h r t hr ht⟩

theorem remaining_iff : Remaining ↔ RootedPrice.Obstruction :=
  reduce.trans equivalence

/-- No assumption on the sizes or denominators of the coefficients.
The approximation may wrap separately at every input. -/
theorem necessary (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (b : Fin r → ℝ) (Q : ℤ) (large : 2^(10*w) < Q)
    (approx : ∀ x, ∃ z : ℤ, |(target x : ℝ) - ∑ j, b j * (read (t j) x : ℝ)
      - Q * (z : ℝ)| ≤ (Q : ℝ)⁻¹) : Full t ∧ 2*w+1 < 6*r := by
  have ok : Full t := by
    apply full hw t ht
    rintro ⟨f,hf,hz,ne⟩
    refine ne (detect target (fun j => read (t j)) f b Q ?_ ?_ hz approx)
    · intro x
      unfold target
      split <;> norm_num
    · refine lt_of_le_of_lt (sum_le_sum (fun i _ => hf i)) ?_
      rw [sum_const, card_univ, card_quad, nsmul_eq_mul]
      push_cast
      rw [← pow_add, show 4*w+6*w = 10*w by omega]
      exact large
  exact ⟨ok, count t ok⟩

/-- Specialize to the cylinder's actual binary word matrices and arbitrary
injective codes at any length. -/
theorem cylinder (hw : 0 < w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    {l : ℕ} (code : Label w → CylinderWire.Word l) (inj : Function.Injective code)
    (b : Fin r → ℝ) (Q : ℤ) (large : 2^(10*w) < Q)
    (approx : ∀ a x c d, ∃ z : ℤ,
      |CylinderWire.crossing (code a) (code x) (code c) (code d) -
       ∑ j, b j * (↑(CylinderShop.top (t j) a x * CylinderShop.bottom (t j) c d).trace : ℝ)
       - Q * (z : ℝ)| ≤ (Q : ℝ)⁻¹) :
    Full t ∧ 2*w+1 < 6*r := by
  apply necessary hw t ht b Q large
  rintro ⟨⟨a,x⟩,c,d⟩
  simpa only [read,target,CylinderShop.around,CylinderWire.crossing_eq,inj.eq_iff,
    Int.cast_ite,Int.cast_one,Int.cast_zero] using approx a x c d

/-- Explicit exclusion at every positive width for the original fit. -/
theorem no_fit (hw : 0 < w) (small : 6 * 2^(w/D) ≤ 2*w+1) :
    ¬ RootedPrice.Fit 11 D w := by
  apply blocks (C := 6) hw
  exact fun r t hr ht => linear hw t ht ((Nat.mul_le_mul_left _ hr).trans small)

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.reduce
#print axioms FieldTarget.CylinderTest.remaining_iff
#print axioms FieldTarget.CylinderTest.necessary
#print axioms FieldTarget.CylinderTest.cylinder
#print axioms FieldTarget.CylinderTest.no_fit
