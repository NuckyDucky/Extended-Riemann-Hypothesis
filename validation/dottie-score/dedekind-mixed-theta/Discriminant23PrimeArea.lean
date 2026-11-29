import Discriminant23RealFold
import Discriminant23PrimeMellin
import DyadicWindowArea

/-! Either one-sided area of the actual discriminant `-23` prime reading
can furnish the nonvanishing certificate. -/

namespace FieldTarget

open DyadicPrimeWindow

noncomputable section

local notation "g23" => (logWindow discriminant23PrimeLogWeight (1 / 2))
local notation "Z23" => (shiftedZeros discriminant23ClassFactor (1 / 2))

/-- The lesser of the two signed areas on the same log-cutoff interval.
The shift by one half is already included in the prime reading. -/
def discriminant23SmallerPrimeArea (δ U : ℝ) : ℝ :=
  min (windowPositiveArea g23 0 δ U) (windowPositiveArea (fun u => -g23 u) 0 δ U)

private theorem discriminant23_shiftedZeros_nonreal : ∀ z ∈ Z23, z.im ≠ 0 := by
  intro z hz him
  have hre : 0 < (z + ((1 / 2 : ℝ) : ℂ)).re := by
    have hz₀ : 0 < z.re := hz.1
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  exact discriminant23_classFactor_ne_zero_of_real hre (by simp [him]) hz.2

/-- A zero displaced by more than `κ` forces both signed areas above
`exp (κ * U)` on every sufficiently late window of the chosen width. -/
theorem discriminant23_offline_zero_forces_both_prime_areas
    {κ δ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hδ : 0 < δ) {w : ℂ}
    (hw : 1 / 2 + κ < w.re) (hz : discriminant23CharacterFold w = 0) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, Real.exp (κ * U) < discriminant23SmallerPrimeArea δ U := by
  let z : ℂ := w - ((1 / 2 : ℝ) : ℂ)
  have hzRe : κ < z.re := by
    change κ < w.re - 1 / 2
    linarith
  have hZero := (discriminant23_classFactor_zero_iff_fold
    (by linarith : 0 < w.re)).mpr hz
  have hz₀ : z ∈ Z23 :=
    ⟨hκ.trans hzRe, by simpa only [z, sub_add_cancel] using hZero⟩
  have hP := discriminant23_classFactor_primeWindow_poleData
  have hNeg := poleData_neg_of_no_real hP discriminant23_shiftedZeros_nonreal
  obtain ⟨Upos, hPos⟩ := pole_forces_eventual_positive_area hP hκ hκ₁ hδ hz₀ hzRe
  obtain ⟨Uneg, hNeg⟩ := pole_forces_eventual_positive_area hNeg hκ hκ₁ hδ hz₀ hzRe
  refine ⟨max Upos Uneg, fun U hU => ?_⟩
  exact lt_min (hPos U ((le_max_left _ _).trans hU)) (hNeg U ((le_max_right _ _).trans hU))

/-- On arbitrarily late windows it suffices that at least one of the two
signed areas fits the budget. The choice can depend on the window. -/
theorem discriminant23_classFold_ne_zero_of_cofinal_prime_area
    {κ δ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀, discriminant23SmallerPrimeArea δ U ≤ Real.exp (κ * U))
    {w : ℂ} (hw : 1 / 2 + κ < w.re) :
    discriminant23CharacterFold w ≠ 0 := by
  intro hz
  obtain ⟨U₀, hLarge⟩ := discriminant23_offline_zero_forces_both_prime_areas hκ hκ₁ hδ hw hz
  obtain ⟨U, hU, hSmall⟩ := hArea U₀
  exact (not_lt_of_ge hSmall) (hLarge U hU)

#check @discriminant23_classFold_ne_zero_of_cofinal_prime_area
#print discriminant23SmallerPrimeArea
#print axioms discriminant23_offline_zero_forces_both_prime_areas
#print axioms discriminant23_classFold_ne_zero_of_cofinal_prime_area

end
end FieldTarget
