import SexticQuaternionTriples
import PrimeHornFlip829

namespace PrimeHorn.Triples
noncomputable section
open Finset FieldTarget
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass
open private count_eq from PrimeHornFlip829

theorem coefficient_from_cubic (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    signedPrimeCoefficient P p = 1-((Flip829.codeHits p).card : ℝ) := by
  have h := sextic_prime_score_from_theta_codes hp h23
  rw [relativeGoodPrimeScore_eq_twice_classLogWeight, ← signedPrimeCoefficient_mul_log P,
    ← count_eq hp.pos] at h
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  apply mul_right_cancel₀ hl.ne'
  linarith

set_option maxRecDepth 8192 in
private theorem symmetric_counts :
    (Flip829.codeHits 47).card = 0 ∧ (Flip829.codeHits 59).card = 3 ∧
    (Flip829.codeHits 71).card = 0 := by decide +kernel

def symmetricTrio (P : PlaceChoices) : Trio P where
  a := 47
  b := 59
  c := 71
  ab := by decide
  bc := by decide
  weights := by
    right; left
    rw [coefficient_from_cubic P (p := 47) (by decide) (by decide),
      coefficient_from_cubic P (p := 59) (by decide) (by decide),
      coefficient_from_cubic P (p := 71) (by decide) (by decide),
      symmetric_counts.1,symmetric_counts.2.1,symmetric_counts.2.2]
    norm_num

/-- The central green cancels the two cycles in number. While all three
are in the box, their actual logarithmic contribution is strictly negative. -/
theorem symmetric_log_excess :
    discriminant23PrimeLogWeight 47 + discriminant23PrimeLogWeight 59 +
      discriminant23PrimeLogWeight 71 = Real.log ((3337:ℝ)/3481) ∧
      Real.log ((3337:ℝ)/3481) < 0 := by
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  rw [← signedPrimeCoefficient_mul_log P 47, ← signedPrimeCoefficient_mul_log P 59,
    ← signedPrimeCoefficient_mul_log P 71, coefficient_from_cubic P (p := 47) (by decide) (by decide),
    coefficient_from_cubic P (p := 59) (by decide) (by decide),
    coefficient_from_cubic P (p := 71) (by decide) (by decide),
    symmetric_counts.1,symmetric_counts.2.1,symmetric_counts.2.2]
  constructor
  · rw [show (3337:ℝ)=47*71 by norm_num, show (3481:ℝ)=59*59 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast
    ring
  · exact Real.log_neg (by norm_num) (by norm_num)

private theorem four_cubic_greens :
    ((Icc 59 173).filter (fun p => p.Prime ∧ (Flip829.codeHits p).card = 3)) =
      {59,101,167,173} := by
  decide +kernel

open scoped Classical in
/-- Four successive actual greens delimit three adjacent green blocks. -/
theorem first_three_green_blocks (P : PlaceChoices) :
    ((Icc 59 173).filter (AllRanks.greenStep P)) = {59,101,167,173} := by
  rw [← four_cubic_greens]
  apply filter_congr
  intro p hp
  have h23 : p ≠ 23 := by have := (mem_Icc.mp hp).1; omega
  by_cases hpr : p.Prime
  · have h := coefficient_from_cubic P hpr h23
    simp [signedPrimeCoefficient,hpr,h23] at h
    simp only [AllRanks.greenStep,hpr,h23,ne_eq,true_and,not_false_eq_true,and_self]
    constructor <;> intro eqn
    · have t : (decodedPrimeTrace P p : ℝ) = 2 := by exact_mod_cast eqn
      exact_mod_cast (show ((Flip829.codeHits p).card:ℝ) = 3 by linarith)
    · rw [eqn] at h
      exact_mod_cast (show ((decodedPrimeTrace P p):ℝ) = 2 by push_cast at h; linarith)
  · simp [AllRanks.greenStep,hpr]

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.coefficient_from_cubic
#print axioms PrimeHorn.Triples.symmetricTrio
#print axioms PrimeHorn.Triples.symmetric_log_excess
#print axioms PrimeHorn.Triples.first_three_green_blocks
