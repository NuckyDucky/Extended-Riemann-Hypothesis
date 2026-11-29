import Discriminant23PrimeMellin
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.landauWindow

/-! The signed window estimate on the actual rational primes implies
nonvanishing of the discriminant `-23` class factor. -/

namespace FieldTarget

theorem discriminant23_classFold_ne_zero_of_primeWindow
    {β δ : ℝ} (hβ : 1 / 2 < β) (hβ₁ : β < 1) (hδ : 0 < δ)
    (hW : Deduction.WindowHypU (DyadicPrimeWindow.logWindow discriminant23PrimeLogWeight (1 / 2))
      (β - 1 / 2) δ)
    {w : ℂ} (hw : β < w.re) :
    discriminant23CharacterFold w ≠ 0 := by
  intro hFold
  have hRe : 1 / 2 < w.re := hβ.trans hw
  have hZero := (discriminant23_classFactor_zero_iff_fold
    ((by norm_num : (0 : ℝ) < 1 / 2).trans hRe)).mpr hFold
  let z : ℂ := w - ((1 / 2 : ℝ) : ℂ)
  have hzRe : z.re = w.re - 1 / 2 := by simp [z]
  have hz : z ∈ DyadicPrimeWindow.shiftedZeros discriminant23ClassFactor (1 / 2) := by
    exact ⟨by rw [hzRe]; linarith, by simpa only [z, sub_add_cancel] using hZero⟩
  have h := Deduction.landau_window discriminant23_classFactor_primeWindow_poleData
    (by linarith : 0 < β - 1 / 2) (by linarith : β - 1 / 2 < 1) hδ hW z hz
  rw [hzRe] at h
  linarith

#check @discriminant23_classFold_ne_zero_of_primeWindow
#print Deduction.WindowHypU
#print axioms Deduction.landau_window
#print axioms discriminant23_classFold_ne_zero_of_primeWindow

end FieldTarget
