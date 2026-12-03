import TwoScalePrimeWeights
import PrimeCylinderAudit

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget PrimeHorn SuperZetaResearch.LiuComparison

noncomputable section

set_option maxRecDepth 10000

/-- Grant's nonsplit-prime coefficient vanishes at every nonzero square
modulo the auxiliary prime, independently of the progression modulus. -/
theorem lambdaClass_zero_of_square {d : ℕ} [Fact d.Prime] (M n : ℕ)
    (hn : (n : ZMod d) ≠ 0) (hs : IsSquare (n : ZMod d)) : lambdaClass d M n = 0 := by
  have hχ : chiK d n = 1 := (chiK_eq_legendreSym d n).trans ((legendreSym.eq_one_iff' d hn).2 hs)
  simp [lambdaClass, hχ]

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The same square 9 modulo 23 gives opposite sextic weights at 101 and
193. Grant's coefficient vanishes for both primes for every modulus M. -/
theorem square_nine_weights (M : ℕ) :
    (101 : ZMod 23) = 9 ∧ (193 : ZMod 23) = 9 ∧
    lambdaClass 23 M 101 = 0 ∧ lambdaClass 23 M 193 = 0 ∧
    discriminant23PrimeLogWeight 101 = -2 * Real.log 101 ∧
    discriminant23PrimeLogWeight 193 = Real.log 193 := by
  have l (n : ℕ) (hn : (n : ZMod 23) = 9) : lambdaClass 23 M n = 0 := by
    apply lambdaClass_zero_of_square
    · rw [hn]
      intro h
      have hf := congrArg ZMod.val h
      change (9 : ℕ) = 0 at hf
      contradiction
    · rw [hn]; exact ⟨3, rfl⟩
  let P : PlaceChoices := fun _ hp ↦ chooseSexticPlaces hp
  have weight (p : ℕ) (hp : p.Prime) (hr : p ≠ 23) :
      discriminant23PrimeLogWeight p = (1 - (cubicRootCount p : ℝ)) * Real.log p := by
    rw [← signedPrimeCoefficient_mul_log P, signedPrimeCoefficient, ite_eq_left ⟨hp,hr⟩,
      CylinderAudit.painted_trace_eq_displayed_roots_sub_one P hp hr]
    ring
  refine ⟨rfl, rfl, l 101 rfl, l 193 rfl, ?_, ?_⟩
  · rw [weight 101 (by decide) (by decide), show cubicRootCount 101 = 3 by decide +kernel]
    norm_num
  · rw [weight 193 (by decide) (by decide), show cubicRootCount 193 = 0 by decide +kernel]
    norm_num

/-- Even knowing both the residue and the nonsplit-prime coefficient at d=23
does not determine which signed sextic coefficient the prime contributes. -/
theorem no_sextic_score_from_quadratic_reading (M : ℕ) :
    ¬ ∃ f : ZMod 23 → ℝ → ℝ, ∀ p : ℕ, p.Prime → p ≠ 23 →
      f p (lambdaClass 23 M p) * Real.log p = discriminant23PrimeLogWeight p := by
  rintro ⟨f, hf⟩
  obtain ⟨r, s, h, k, w, v⟩ := square_nine_weights M
  have a := hf 101 (by decide) (by decide)
  have b := hf 193 (by decide) (by decide)
  push_cast at a b
  rw [r, h, w] at a
  rw [s, k, v] at b
  have aa : f 9 0 = -2 := mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<101)).ne' a
  rw [aa] at b
  linarith [Real.log_pos (by norm_num : (1:ℝ)<193)]

/-- Changing the auxiliary prime to 7 actually separates these two primes
in the unrestricted progression modulo 1. -/
theorem auxiliary_seven_separates :
    lambdaClass 7 1 101 = 2 * Real.log 101 ∧ lambdaClass 7 1 193 = 0 := by
  have hχ : chiK 7 (101 : ℕ) = -1 := by
    rw [chiK_eq_legendreSym, legendreSym.eq_neg_one_iff']
    have hs : ∀ i : Fin 7, i.val * i.val % 7 ≠ 3 := by
      intro i
      fin_cases i <;> decide
    rintro ⟨y, hy⟩
    exact hs y (congrArg ZMod.val hy).symm
  constructor
  · have hr : @ArithmeticFunction.vonMangoldt.residueClass 1 1 101 = Real.log 101 := by
      rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem
        (show (101 : ℕ) ∈ {n : ℕ | (n : ZMod 1) = 1} from Subsingleton.elim _ _)]
      exact ArithmeticFunction.vonMangoldt_apply_prime (by decide)
    change (@ArithmeticFunction.vonMangoldt.residueClass 1 1 101) *
      (1 - ((chiK 7 (101 : ℕ) : ℤ) : ℝ)) = _
    rw [hr, hχ]
    push_cast
    ring
  · apply lambdaClass_zero_of_square 1 193 _ ⟨2, rfl⟩
    intro h
    have hf := congrArg ZMod.val h
    change (4 : ℕ) = 0 at hf
    contradiction

/-- Consecutive ordered marks recover the exact residual for every integer
in both finite sums, with the same sign at both cutoffs. -/
theorem sextic_drop_from_ordered_paint (P : PlaceChoices) (d M : ℕ)
    [Fact d.Prime] [NeZero M] (a : ℝ) {x : ℝ} (hx : 0 < x) :
    let Q := paintedPath (sexticStep P)
    let residual := fun n ↦ 2 * pathLogWeight Q n - a * lambdaClass d M n
    classPrimeCutoffPotential x - classPrimeCutoffPotential (2*x) =
      a * (primeError d M (2*x) - primeError d M x + Real.log 2 / M.totient) +
      (reciprocalRamp residual (2*x) - reciprocalRamp residual x) := by
  simpa only [sextic_path_weight] using sextic_drop_from_primeError d M a hx

end

#print axioms lambdaClass_zero_of_square
#print axioms square_nine_weights
#print axioms no_sextic_score_from_quadratic_reading
#print axioms auxiliary_seven_separates
#print axioms sextic_drop_from_ordered_paint
end SuperZetaResearch.Discriminant23SplitMass
