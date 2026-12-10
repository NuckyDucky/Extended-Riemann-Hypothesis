import GaussianCenteredHistoric

/-! Degree-controlled actual number-field coefficients. All degree and
norm regrouping arguments use the historical Dedekind supplier. -/
namespace FieldTarget
open Complex NumberField ArtinPrimitiveRootsConjecture
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem numberFieldMangoldt_primePower_degree_bound
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    0 ≤ numberFieldMangoldt K (p^k) ∧
      numberFieldMangoldt K (p^k) ≤ (Module.finrank ℚ K:ℝ)*Real.log p := by
  rw [numberFieldMangoldt_primePower K hp hk]
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hmass : (residueDegreeMass K p k:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast residueDegreeMass_le_finrank K hp k
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hlog,mul_le_mul_of_nonneg_right hmass hlog⟩

theorem numberFieldMangoldt_degree_bound (n : ℕ) :
    0 ≤ numberFieldMangoldt K n ∧
      numberFieldMangoldt K n ≤ (Module.finrank ℚ K:ℝ)*(n:ℝ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨h0,h1⟩ := numberFieldMangoldt_primePower_degree_bound K p hp k hk
    have hpn : (p:ℝ) ≤ ((p^k:ℕ):ℝ) := by
      exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')
    exact ⟨h0,h1.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_self (Nat.cast_nonneg p)).trans hpn) (Nat.cast_nonneg _))⟩
  · rw [numberFieldMangoldt_off_primePowers K hn]
    exact ⟨le_rfl,by positivity⟩

/-- The old centered coefficient is unchanged at every positive integer.
The value at zero is set to zero because the L-series excludes zero. -/
def allFieldGaussianCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else GaussianCenteredHistoric.centeredDedekindPrimeScore K n

theorem allFieldGaussianCoeff_zero : allFieldGaussianCoeff K 0 = 0 := by
  simp [allFieldGaussianCoeff]

theorem allFieldGaussianCoeff_bound (n : ℕ) :
    ‖(allFieldGaussianCoeff K n:ℂ)‖ ≤
      ((Module.finrank ℚ K:ℝ)+1)*(n:ℝ) := by
  by_cases hn : n=0
  · subst n
    simp [allFieldGaussianCoeff]
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [allFieldGaussianCoeff,ite_eq_right hn,GaussianCenteredHistoric.centeredDedekindPrimeScore,
      Complex.norm_real]
    by_cases hp : n.Prime
    · rw [ite_eq_left hp]
      obtain ⟨h0,h1⟩ := numberFieldMangoldt_degree_bound K n
      calc
        _ ≤ ‖(1:ℝ)‖+‖numberFieldMangoldt K n‖ := norm_sub_le _ _
        _ = 1+numberFieldMangoldt K n := by simp [Real.norm_of_nonneg h0]
        _ ≤ _ := by nlinarith only [h1,hn1]
    · rw [ite_eq_right hp,sub_zero,norm_one]
      have hd : (0:ℝ) ≤ (Module.finrank ℚ K:ℝ) := Nat.cast_nonneg _
      have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
      nlinarith only [hn1,mul_nonneg hd hn0]

theorem allFieldGaussianCoeff_prime (p : ℕ) (hp : p.Prime) :
    allFieldGaussianCoeff K p =
      1-(residueDegreeMass K p 1:ℝ)*Real.log p := by
  have h := numberFieldMangoldt_primePower K hp (k:=1) (by decide)
  rw [pow_one] at h
  simp [allFieldGaussianCoeff, hp.ne_zero, GaussianCenteredHistoric.centeredDedekindPrimeScore,hp,h]

end
end FieldTarget

#print axioms FieldTarget.numberFieldMangoldt_primePower_degree_bound
#print axioms FieldTarget.numberFieldMangoldt_degree_bound
#print axioms FieldTarget.allFieldGaussianCoeff_zero
#print axioms FieldTarget.allFieldGaussianCoeff_bound
#print axioms FieldTarget.allFieldGaussianCoeff_prime
