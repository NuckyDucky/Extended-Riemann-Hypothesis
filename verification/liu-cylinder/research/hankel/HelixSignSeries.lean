import HelixExcess
import HelixThird
import HelixOrders

/-! The sign difference sees a Dirichlet L-function at every dimension.
The factorization relating it to the silent series also holds at zeros. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
open scoped LSeries.notation

def signTerms (d n : ℕ) : ℂ := if n = 0 then 0 else (excess d n : ℂ)

theorem sign_zero : signTerms 0 = (fun n : ℕ => (chi n : ℂ)) ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [signTerms,hn]
  rw [signTerms,ite_eq_right hn,excess_zero (Nat.pos_of_ne_zero hn),Int.cast_sum]

theorem sign_step (d : ℕ) : signTerms (d+1) = signTerms d ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [signTerms,hn]
  rw [signTerms,ite_eq_right hn,excess_step d (Nat.pos_of_ne_zero hn),Int.cast_sum]
  exact sum_congr rfl fun k hk => (ite_eq_right (Nat.pos_of_mem_divisors hk).ne').symm

def signFormula (d : ℕ) (s : ℂ) := third.LFunction s * riemannZeta s ^ (d+1)

theorem sign_sum (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (signTerms d) s (signFormula d s) := by
  have hz := LSeriesHasSum_one hs
  induction d with
  | zero =>
    rw [sign_zero,signFormula,pow_one]
    exact (third_sum hs).convolution hz
  | succ d ih =>
    rw [sign_step,signFormula,pow_succ,← mul_assoc]
    exact ih.convolution hz

theorem sign_series {ps : List ℕ} (hi : independent ps) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => ((shade ps n (0 < ·)).ncard : ℂ) -
      (shade ps n (· < 0)).ncard) s (signFormula ps.length s) := by
  refine (LSeriesHasSum_congr _ _ ?_).mpr (sign_sum ps.length hs)
  intro n hn
  rw [signTerms,ite_eq_right hn,← excess_read hi (Nat.pos_of_ne_zero hn)]
  push_cast
  rfl

theorem sign_by_silent (d : ℕ) (s : ℂ) :
    signFormula d s = silentFormula d s * (3:ℂ)^s * third.LFunction s := by
  have ht : (3:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  unfold signFormula silentFormula
  field_simp

theorem sign_order (d : ℕ) {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt (signFormula d) s =
      analyticOrderAt third.LFunction s + analyticOrderAt (silentFormula d) s := by
  have hl := (DirichletCharacter.differentiable_LFunction third_nonprincipal).analyticAt s
  have hz := analyticOn_riemannZeta s hs
  change analyticOrderAt (third.LFunction * riemannZeta ^ (d+1)) s = _
  rw [analyticOrderAt_mul hl (hz.pow _),analyticOrderAt_pow hz,silent_order _ hs]

#print axioms sign_series
#print axioms sign_by_silent
#print axioms sign_order
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
