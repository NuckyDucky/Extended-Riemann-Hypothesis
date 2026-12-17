import DedekindZetaZeroFree.LFunctions.Dedekind.ReciprocalGammaFactor
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic.GCongr

/-! Comparison of the actual archimedean factors at consecutive even
integers. Both bounds use the same polynomial step of degree [K : ℚ]. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex NumberField NumberField.InfinitePlace
open DedekindZetaZeroFree.AbelianQuotient

variable (K : Type) [Field K] [NumberField K]

def G (n : ℕ) : ℝ := ‖zetaGammaFactor K (2*(n:ℂ))‖
def discNorm : ℝ := ‖((|discr K| : ℤ) : ℂ)‖

theorem discNorm_pos : 0 < discNorm K :=
  norm_pos_iff.mpr (by simp [NumberField.discr_ne_zero K])

theorem G_pos {n : ℕ} (hn : 1 ≤ n) : 0 < G K n := by
  have h : 1 < (2*(n:ℂ)).re := by
    have h' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp [mul_re]; linarith
  apply norm_pos_iff.mpr
  intro he
  have e := zetaGammaReciprocal_mul_factor K _ h
  simp [he] at e

def step (n : ℕ) :=
  discNorm K * ((n:ℝ)/Real.pi)^(nrRealPlaces K + nrComplexPlaces K) *
    (((n:ℝ)+1/2)/Real.pi)^nrComplexPlaces K

theorem G_step {n : ℕ} (hn : 1 ≤ n) : G K (n+1) = G K n * step K n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ((|discr K| : ℤ) : ℂ) ≠ 0 := by simp [NumberField.discr_ne_zero K]
  have h0 : 2*(n:ℂ) ≠ 0 := by exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h1 : 2*(n:ℂ)+1 ≠ 0 := by
    intro h
    have := congrArg re h
    simp [mul_re] at this
    linarith
  have hav : ‖2*(n:ℂ)+1‖ = 2*(n:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+1)
  rw [G,G,zetaGammaFactor,zetaGammaFactor,Nat.cast_succ,mul_add,mul_one,
    add_div, div_self two_ne_zero,Complex.cpow_add _ _ hc,Complex.cpow_one,
    ← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one (2*(n:ℂ)),
    show 2*(n:ℂ)+2+1 = 2*n+1+2 by ring,Gammaℝ_add_two h1,Gammaℝ_add_two h0]
  simp only [norm_mul,norm_pow,norm_div,hav,Complex.norm_ofNat,Complex.norm_natCast,
    Complex.norm_of_nonneg Real.pi_pos.le,step,discNorm,pow_add]
  rw [show 2*(n:ℝ)+1 = 2*(n+1/2) by ring]
  simp only [show ∀ a b : ℝ, a * (2*b) / 2 / Real.pi = a * (b / Real.pi) from
    fun a b => by ring, mul_pow]
  ring

theorem degree_eq : Module.finrank ℚ K =
    nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K := by
  have h := card_add_two_mul_card_eq_rank (K:=K)
  omega

theorem step_lower (n : ℕ) :
    discNorm K * ((n:ℝ)/Real.pi)^Module.finrank ℚ K ≤ step K n := by
  rw [degree_eq K,pow_add,← mul_assoc,step]
  have hd := discNorm_pos K
  gcongr
  linarith

theorem step_upper {n : ℕ} (hn : 1 ≤ n) :
    step K n ≤ discNorm K * 2^Module.finrank ℚ K * (n:ℝ)^Module.finrank ℚ K := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd := discNorm_pos K
  rw [mul_assoc,← mul_pow,degree_eq K,pow_add,← mul_assoc,step]
  have hπ := Real.pi_gt_three
  have h1 : (n:ℝ)/Real.pi ≤ 2*n := by rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have h2 : ((n:ℝ)+1/2)/Real.pi ≤ 2*n := by rw [div_le_iff₀ Real.pi_pos]; nlinarith
  gcongr

theorem step_top : Tendsto (step K) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ)/Real.pi) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact tendsto_atTop_mono (step_lower K)
    (((tendsto_pow_atTop hd.ne').comp hl).const_mul_atTop (discNorm_pos K))

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.G_step
#print axioms FieldTarget.NewtonReview.SquareTest.step_top
