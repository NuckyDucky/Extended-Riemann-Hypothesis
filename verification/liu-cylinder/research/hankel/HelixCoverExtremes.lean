import HelixNoPair

/-! Sharp designs near the edges and in the interior of the cube. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ι : Type*} [Fintype ι] {q : ι → Fin 3 → ℕ}

/-- When three factors of residue two are available, the two nonzero
slices both need three contributions. -/
theorem need_four (h : coversDigits 1 3 q) : 4 ≤ Fintype.card ι := by
  have table : ∀ a b c : Fin 3, a ≠ 0 → (b ≠ 0 ∨ c ≠ 0) →
      usesDigit 0 a b c ≤ 1 ∧ usesDigit 2 a b c ≤ 3 := by decide +kernel
  have many (a : Fin 3) (ha : a ≠ 0) : 3 ≤ (sliceSet q a).card := by
    apply slice_min
    intro b c hbc
    have z := table a b c ha hbc
    exact h a b c z.1 z.2
  obtain ⟨l,hl⟩ := h 0 1 1 (by decide) (by decide)
  have h₀ : 0 < (sliceSet q 0).card :=
    card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl.1⟩⟩
  have h₁ := many 1 (by decide)
  have h₂ := many 2 (by decide)
  have hd := slice_total q
  omega

/-- In the balanced case only the corners 000 and 222 are missing.
Reflection puts the second missing corner in the same position as the first. -/
theorem need_five (h : coversDigits 2 2 q) : 5 ≤ Fintype.card ι := by
  have table : ∀ a b c : Fin 3, a ≠ 2 → (b ≠ 0 ∨ c ≠ 0) →
      usesDigit 0 a b c ≤ 2 ∧ usesDigit 2 a b c ≤ 2 := by decide +kernel
  have many {p : ι → Fin 3 → ℕ} (hp : coversDigits 2 2 p)
      (a : Fin 3) (ha : a ≠ 2) : 3 ≤ (sliceSet p a).card := by
    apply slice_min
    intro b c hbc
    have z := table a b c ha hbc
    exact hp a b c z.1 z.2
  have h₀ := many h 0 (by decide)
  have h₁ := many h 1 (by decide)
  have h₂ := many h.reflect 0 (by decide)
  rw [reflect_slice] at h₂
  have hd := slice_total q
  omega

/-- Each row allows a zero in one place, and misses digit 2 there. -/
def threePhases : Fin 3 → Fin 3 → ℕ := ![![1,0,0],![0,1,0],![0,0,1]]

theorem one_design (s : ℕ) : coversDigits 0 s (fun _ : Fin 1 => ![0,0,0]) := by
  have table : ∀ a b c : Fin 3, usesDigit 0 a b c ≤ 0 → hits ![0,0,0] a b c := by
    decide +kernel
  exact fun a b c ha _ => ⟨0,table a b c ha⟩

theorem three_design : coversDigits 1 2 threePhases := by
  unfold coversDigits
  decide +kernel

theorem four_design (s : ℕ) : coversDigits 1 s fourPhases := by
  have table : ∀ a b c : Fin 3, usesDigit 0 a b c ≤ 1 →
      ∃ i, hits (fourPhases i) a b c := by decide +kernel
  exact fun a b c ha _ => table a b c ha

theorem five_design (k s : ℕ) : coversDigits k s fivePhases := by
  have table : ∀ a b c : Fin 3, ∃ i, hits (fivePhases i) a b c := by decide +kernel
  exact fun a b c _ _ => table a b c

#print axioms need_four
#print axioms need_five
#print axioms one_design
#print axioms three_design
#print axioms four_design
#print axioms five_design
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
