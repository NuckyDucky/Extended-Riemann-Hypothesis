import Verified
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace PrimeOrb.QuatPlane31
noncomputable section
open scoped Quaternion ComplexConjugate

/-- Signed coordinate in the direction perpendicular to the input plane. -/
def height (a c z : ℂ) : ℝ := 2 * (a * z * conj c).im

theorem compression (a c z : ℂ) :
    H a c * H 0 z * star (H a c) =
      H ((height a c z : ℂ) * Complex.I) (act (a^2) (c^2) z) := by
  ext <;> simp [height, H, act, pow_two] <;> ring

theorem normal_image (a c : ℂ) :
    H a c * H Complex.I 0 * star (H a c) =
      H (((Complex.normSq a - Complex.normSq c : ℝ) : ℂ) * Complex.I)
        (-2 * Complex.I * a * c) := by
  ext <;> simp [H, Complex.normSq_apply] <;> ring

theorem compression_energy (a c z : ℂ) :
    Complex.normSq (act (a^2) (c^2) z) + (height a c z)^2 =
      (Complex.normSq a + Complex.normSq c)^2 * Complex.normSq z := by
  have h := congrArg Quaternion.normSq (compression a c z)
  rw [map_mul, map_mul, Quaternion.normSq_star, norm, norm, norm] at h
  simp only [map_zero, zero_add, map_mul, Complex.normSq_I, mul_one,
    Complex.normSq_ofReal] at h
  rw [add_comm, pow_two (height a c z), ← h]
  ring

theorem spin_reverse (q x : ℍ[ℝ]) :
    star q * (q * x * star q) * q = (Quaternion.normSq q)^2 • x := by
  rw [← mul_assoc, ← mul_assoc, Quaternion.star_mul_self, mul_assoc,
    Quaternion.star_mul_self, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul,
    smul_smul, pow_two]

/-- The full image recovers the input even when the planar map is singular. -/
theorem recover (a c z : ℂ) (hne : H a c ≠ 0) :
    ((Complex.normSq a + Complex.normSq c)^2)⁻¹ •
      (star (H a c) * H ((height a c z : ℂ) * Complex.I) (act (a^2) (c^2) z) *
        H a c) = H 0 z := by
  rw [← compression, spin_reverse, ← norm, inv_smul_smul₀]
  exact pow_ne_zero _ (Quaternion.normSq_ne_zero.mpr hne)

theorem complex_root (U : ℂ) : ∃ a : ℂ, a^2 = U :=
  ⟨_, Complex.cpow_nat_inv_pow U (n := 2) (by decide)⟩

/-- A single pair of roots realizes the entire map, for every input. -/
theorem realize (U V : ℂ) :
    ∃ a c : ℂ, a^2 = U ∧ c^2 = V ∧ ∀ z : ℂ,
      H a c * H 0 z * star (H a c) =
        H ((height a c z : ℂ) * Complex.I) (act U V z) ∧
      Complex.normSq (act U V z) + (height a c z)^2 =
        (Complex.normSq a + Complex.normSq c)^2 * Complex.normSq z := by
  obtain ⟨a, rfl⟩ := complex_root U
  obtain ⟨c, rfl⟩ := complex_root V
  exact ⟨a, c, rfl, rfl, fun z => ⟨compression a c z, compression_energy a c z⟩⟩

/-- In terms of the original coefficients, the dilation is ‖U‖ + ‖V‖. -/
theorem realize_recover (U V : ℂ) :
    ∃ a c : ℂ, a^2 = U ∧ c^2 = V ∧ ∀ z : ℂ,
      H a c * H 0 z * star (H a c) =
        H ((height a c z : ℂ) * Complex.I) (act U V z) ∧
      ‖act U V z‖^2 + (height a c z)^2 = (‖U‖ + ‖V‖)^2 * ‖z‖^2 ∧
      (U ≠ 0 ∨ V ≠ 0 →
        ((‖U‖ + ‖V‖)^2)⁻¹ •
          (star (H a c) * H ((height a c z : ℂ) * Complex.I) (act U V z) *
            H a c) = H 0 z) := by
  obtain ⟨a, c, ha, hc, h⟩ := realize U V
  have scale : Complex.normSq a + Complex.normSq c = ‖U‖ + ‖V‖ := by
    rw [← ha, ← hc, norm_pow, norm_pow, Complex.sq_norm, Complex.sq_norm]
  refine ⟨a, c, ha, hc, fun z => ⟨(h z).1, ?_, ?_⟩⟩
  · rw [Complex.sq_norm, Complex.sq_norm, ← scale]
    exact (h z).2
  · intro hn
    have hp : 0 < ‖U‖ + ‖V‖ := by
      rcases hn with hu | hv
      · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu) (norm_nonneg _)
      · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hv)
    have hq : H a c ≠ 0 := Quaternion.normSq_ne_zero.mp (by rw [norm, scale]; exact hp.ne')
    rw [← scale, ← ha, ← hc]
    exact recover a c z hq

#print axioms realize_recover
#print axioms compression
#print axioms normal_image
#print axioms compression_energy
#print axioms spin_reverse
#print axioms recover
#print axioms complex_root
#print axioms realize

end
end PrimeOrb.QuatPlane31
