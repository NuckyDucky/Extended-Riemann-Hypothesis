import CylinderBoolean

/-!
# A finite counting problem with independent columns

A table now counts allowed loops with two horizontal and two vertical
indices. We may discard all redundant columns after passing to indicators.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C D : ℕ}

def Independent (t : Fin r → Term w) : Prop :=
  LinearIndependent ℚ (fun j => fun x => (read (t j) x : ℚ))

theorem normalize (t : Fin r → Term w) (ht : ∀ j, Binary (t j)) :
    ∃ (s : ℕ) (z : Fin s → Term w), s ≤ r * 16 ∧
      (∀ i, Ordinary (z i)) ∧ Independent z ∧
      ∀ B, Separates B z → Separates B t := by
  let T (p : Fin r × Signs) := part (pad (t p.1)) p.2
  let M (x : Quad w) (p : Fin r × Signs) := read (T p) x
  obtain ⟨p,li,kill⟩ := select_basis M
  refine ⟨dim M,T ∘ p,?_,fun i => part_ordinary _ _,li,?_⟩
  · have h : Fintype.card (Fin r × Signs) = r*16 := by simp [Signs]
    exact (Matrix.rank_le_card_width (rational M)).trans h.le
  · rintro B ⟨f,hf,hz,ne⟩
    exact ⟨f,hf,fun j => recover _ (ht j) f (fun s => kill f hz (j,s)),ne⟩

theorem absorb (hD : 0 < D) (hw : 8*D ≤ w) (hr : r ≤ 2^(w/(2*D))) :
    r*16 ≤ 2^(w/D) := by
  refine le_trans (Nat.mul_le_mul_right 16 hr) ?_
  rw [show 16 = (2:ℕ)^4 by decide,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hD).mpr
  have := Nat.div_mul_le_self w (2*D)
  nlinarith

/-- Only linearly independent, full-width, nonnegative counts surviving
all the width and rank tests must still be separated. -/
def Counts : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Ordinary (t j)) → Independent t → Dense t → Separates C t

theorem counts_iff_separation : Counts ↔ Separation := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    refine ⟨max 24 C,2*D,by omega,?_⟩
    apply (late.and_eventually (eventually_ge_atTop (8*D))).mono
    intro w h r t hr ht
    obtain ⟨s,z,hs,hz,li,back⟩ := normalize t ht
    apply back
    by_cases small : Separates 24 z
    · exact larger small (le_max_left _ _)
    have hw : 0 < w := by have := h.2; omega
    have good : Dense z := dense hw z (fun i => ordinary_binary (hz i)) small
    exact larger (h.1 s z (hs.trans (absorb hD h.2 hr)) hz li good) (le_max_right _ _)
  · rintro ⟨C,D,hD,late⟩
    exact ⟨C,D,hD,late.mono fun _ h r t hr ht _ _ =>
      h r t hr fun i => ordinary_binary (ht i)⟩

theorem counts_iff : Counts ↔ RootedPrice.Obstruction :=
  counts_iff_separation.trans equivalence

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.normalize
#print axioms FieldTarget.CylinderTest.absorb
#print axioms FieldTarget.CylinderTest.counts_iff_separation
#print axioms FieldTarget.CylinderTest.counts_iff
