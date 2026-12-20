import HelixOriginStep
import HelixSignSeries

/-! The starting and residual signs transpose the powers of the two
Dirichlet factors. Multiplication identities remain valid at common zeros. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
open scoped LSeries.notation

def rawTerms (d n : ℕ) : ℂ := if n = 0 then 0 else (rawExcess d n : ℂ)

theorem raw_base_terms : rawTerms 0 = signTerms 0 := by
  funext n
  simp [rawTerms,signTerms,raw_zero]

theorem raw_next (d : ℕ) :
    rawTerms (d+1) = (fun n : ℕ => (chi n : ℂ)) ⍟ rawTerms d := by
  funext n
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal
      (fun a b => (chi a : ℂ)*rawTerms d b)]
  by_cases hn : n = 0
  · simp [rawTerms,hn]
  have hp := Nat.pos_of_ne_zero hn
  rw [rawTerms,ite_eq_right hn,raw_successor d hp,Int.cast_sum]
  apply sum_congr rfl
  intro t ht
  have ht' : 0 < n/t :=
    Nat.div_pos (Nat.le_of_dvd hp (Nat.mem_divisors.mp ht).1) (Nat.pos_of_mem_divisors ht)
  rw [Int.cast_mul,rawTerms,ite_eq_right ht'.ne']

def rawFormula (d : ℕ) (s : ℂ) := riemannZeta s * third.LFunction s ^ (d+1)

theorem raw_sum (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (rawTerms d) s (rawFormula d s) := by
  induction d with
  | zero =>
    rw [raw_base_terms,show rawFormula 0 s = signFormula 0 s by
      simp [rawFormula,signFormula,mul_comm]]
    exact sign_sum 0 hs
  | succ d ih =>
    rw [raw_next,show rawFormula (d+1) s = third.LFunction s * rawFormula d s by
      unfold rawFormula;rw [pow_succ];ring]
    exact (third_sum hs).convolution ih

theorem raw_series {ps : List ℕ} (hi : independent ps) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => ((firstSet ps n (0 < ·)).ncard : ℂ) -
      (firstSet ps n (· < 0)).ncard) s (rawFormula ps.length s) := by
  refine (LSeriesHasSum_congr _ _ ?_).mpr (raw_sum ps.length hs)
  intro n hn
  rw [rawTerms,ite_eq_right hn,← raw_read hi (Nat.pos_of_ne_zero hn)]
  push_cast
  rfl

theorem raw_order (d : ℕ) {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt (rawFormula d) s =
      analyticOrderAt riemannZeta s + (d+1) • analyticOrderAt third.LFunction s := by
  have hl := (DirichletCharacter.differentiable_LFunction third_nonprincipal).analyticAt s
  have hz := analyticOn_riemannZeta s hs
  change analyticOrderAt (riemannZeta * third.LFunction ^ (d+1)) s = _
  rw [analyticOrderAt_mul hz (hl.pow _),analyticOrderAt_pow hl]

theorem sign_product (d : ℕ) (s : ℂ) :
    signFormula d s * rawFormula d s = (riemannZeta s * third.LFunction s) ^ (d+2) := by
  unfold signFormula rawFormula
  rw [mul_pow,pow_succ _ (d+1),pow_succ (third.LFunction s) (d+1)]
  ring

#print axioms raw_series
#print axioms raw_order
#print axioms sign_product
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
