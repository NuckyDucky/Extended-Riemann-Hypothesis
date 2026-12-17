import LiuAverage

/-! The scalar comparison behind a one-sided estimate, applied to the
actual signed averages. We use arbitrary real heights. The exact cost
of obtaining both height inequalities is stated explicitly. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology LiuPrime

theorem common_height_iff {n d M L I m R : ℝ} (hn : 0 < n) :
    (∃ y : ℝ, d * (M - 3*L) ≤ n*y + 2*d*I ∧ y ≤ M - m*R + L) ↔
      n * (m*R) ≤ d * (4*L + 2*I) - (d-n)*(M+L) := by
  constructor
  · rintro ⟨y,hy,h⟩
    linarith only [hy,mul_le_mul_of_nonneg_left h hn.le]
  · intro h
    exact ⟨M - m*R + L, by linarith only [h], le_rfl⟩

theorem common_height_bound {n d M L I m R : ℝ}
    (hd : 0 < d) (h₁ : n ≤ d) (h₂ : d ≤ 2*n) (hM : 0 ≤ M+L)
    (hy : ∃ y : ℝ, d * (M - 3*L) ≤ n*y + 2*d*I ∧ y ≤ M - m*R + L) :
    m*R ≤ 2*|4*L + 2*I| := by
  have hn : 0 < n := by linarith
  have h := (common_height_iff hn).mp hy
  have hle := mul_le_mul_of_nonneg_left (le_abs_self (4*L + 2*I)) hd.le
  have he := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (4*L + 2*I))
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,hle,he,mul_nonneg (sub_nonneg.mpr h₁) hM]

theorem row_common_height_iff (k D : ℕ) (δ T : ℝ) (i : ℕ)
    (P : Finset Nat.Primes) (a : ℕ) (C M m : ℝ) (hm : 0 < m) (hC : 0 ≤ C) :
    (∃ y L I : ℝ, 0 ≤ L ∧ 0 ≤ I ∧ 4*L + 2*I ≤ m*C*tolerance δ T ∧
      M - 3*L ≤ y + 2*I ∧ y ≤ M - m*(meanRow k D δ T i P a - 1/2) + L) ↔
      meanRow k D δ T i P a ≤ 1/2 + C*tolerance δ T := by
  have he : 0 ≤ tolerance δ T := (Real.exp_pos _).le
  constructor
  · rintro ⟨y,L,I,_,_,hc,hy,hu⟩
    apply le_of_mul_le_mul_left _ hm
    linarith only [hc,hy,hu]
  · intro h
    refine ⟨M-3*(m*C*tolerance δ T/4), m*C*tolerance δ T/4, 0, by positivity,
      le_rfl, by linarith, by linarith, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hm.le]

theorem mass_of_common_height (K : Type) [Field K] [NumberField K]
    {δ T C : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128 ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    {D : ℕ} (hD : ∀ p ∈ P, Split K p ↔ p.val ∣ D)
    {a : ℕ} (ha : a ≤ length T) {n d M L I m : ℝ}
    (hdim : 0 < d) (h₁ : n ≤ d) (h₂ : d ≤ 2*n) (hM : 0 ≤ M+L)
    (hm : 0 < m) (hc : 2*|4*L + 2*I| ≤ m*C*tolerance δ T)
    (hy : ∃ y : ℝ, d * (M - 3*L) ≤ n*y + 2*d*I ∧
      y ≤ M - m*(meanRow (Module.finrank ℚ K) D δ T i P a - 1/2) + L) :
    mass K δ T i P ≤ 1/2 + inflate C*tolerance δ T := by
  apply (compare K hd hδ hT hi hs hD ha).1
  apply le_of_mul_le_mul_left _ hm
  linarith only [hc,common_height_bound hdim h₁ h₂ hM hy]

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.common_height_iff
#print axioms FieldTarget.LiuAverage.common_height_bound
#print axioms FieldTarget.LiuAverage.row_common_height_iff
#print axioms FieldTarget.LiuAverage.mass_of_common_height
