import SquareGammaLine
import SquareVertical
import SquareDeterminant

/-! Uniform bounds for the mixed-theta Mellin reading. The strip width is
allowed to grow. Its two edge estimates are the same by reflection. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex NumberField
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.Hecke

variable (K : Type) [Field K] [NumberField K]

theorem mellin_reflect (s : ℂ) :
    (Theta.mixedThetaPair K).Λ₀ (1-s) = (Theta.mixedThetaPair K).Λ₀ s := by
  let P := Theta.mixedThetaPair K
  have hg : P.g = P.f := mixedThetaPair_global_selfDual K
  have hg₀ : P.g₀ = P.f₀ := rfl
  have hε : P.ε = 1 := rfl
  have hs : P.symm.Λ₀ = P.Λ₀ := by
    unfold WeakFEPair.Λ₀ WeakFEPair.f_modif
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀,
      WeakFEPair.symm_g₀, WeakFEPair.symm_k, WeakFEPair.symm_ε, hg, hg₀, hε, inv_one]
  have he := P.functional_equation₀ s
  rw [hs,hε,one_smul,show P.k = 1 from rfl,ofReal_one] at he
  exact he

theorem completed_right {s : ℂ} (hs : 1 < s.re) :
    (Theta.mixedThetaPair K).Λ s = zetaGammaFactor K s * dedekindZeta K s :=
  ((Theta.mixedThetaPair K).hasMellin (s:=s) hs).2.symm.trans
    (Theta.hasMellin_mixedThetaPair K hs).2

theorem reading_right {s : ℂ} (hs : 1 < s.re) :
    mixedThetaEntireReading K s = s * (1-s) * (zetaGammaFactor K s * dedekindZeta K s) := by
  let P := Theta.mixedThetaPair K
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h := poleCleared_eq P rfl s h0 h1
  rw [← completed_right K hs]
  change s * (1-s) * P.Λ₀ s - P.f₀ = s * (1-s) * P.Λ s
  unfold poleCleared at h
  rw [show P.ε = 1 from rfl,show P.g₀ = P.f₀ from rfl] at h
  linear_combination -h

private theorem inv_term_le {s c : ℂ} (hs : 1 ≤ ‖s‖) : ‖(1/s)*c‖ ≤ ‖c‖ := by
  rw [norm_mul,norm_div,norm_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_le_self zero_le_one hs)

theorem mellin_edge {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH : ∀ z : ℂ, 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ H)
    (s : ℂ) (he : s.re = 2*n) :
    ‖(Theta.mixedThetaPair K).Λ₀ s‖ ≤ G K n * H + 2*‖(Theta.mixedThetaPair K).f₀‖ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 2 ≤ s.re := by linarith
  have h0 : 1 ≤ ‖s‖ := le_trans (by linarith) (Complex.re_le_norm s)
  have h1 : 1 ≤ ‖1-s‖ := by
    rw [norm_sub_rev]
    exact le_trans (by simp; linarith) (Complex.re_le_norm (s-1))
  let P := Theta.mixedThetaPair K
  change ‖P.Λ₀ s‖ ≤ _
  rw [P.Λ₀_eq, show P.ε = 1 from rfl, show P.g₀ = P.f₀ from rfl,
    show P.k = 1 from rfl, ofReal_one, smul_eq_mul, smul_eq_mul]
  have hm : ‖P.Λ s‖ ≤ G K n * H := by
    rw [show P.Λ s = _ from completed_right K (s:=s) (by linarith),norm_mul]
    exact mul_le_mul (gamma_edge K hn he) (hH s hs) (norm_nonneg _) (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [two_mul,← add_assoc]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hm (inv_term_le h0))) (inv_term_le h1)

theorem mellin_growing_strip {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH : ∀ z : ℂ, 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ H)
    (s : ℂ) (hs : ‖s-1/2‖ ≤ n) :
    ‖(Theta.mixedThetaPair K).Λ₀ s‖ ≤ G K n * H + 2*‖(Theta.mixedThetaPair K).f₀‖ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha := le_trans (Complex.abs_re_le_norm (s-1/2)) hs
  simp only [sub_re,div_ofNat_re,one_re,abs_le] at ha
  apply edge_max (Theta.mixedThetaPair K) (a:=1-2*(n:ℝ)) (b:=2*n) (by linarith) _
    (mellin_edge K hn hH) s (by linarith) (by linarith)
  intro z hz
  rw [← mellin_reflect K z]
  exact mellin_edge K hn hH _ (by simp; linarith)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.reading_right
#print axioms FieldTarget.NewtonReview.SquareTest.mellin_growing_strip
