import InnerMotionS3
import Discriminant23GaussianAreaTransfer
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Apply the identical corner readout to the actual Galois action.
Use chosen prime towers only to label the action; the local coefficient
and variation are invariant under relabeling. Keep the ramified atom. -/
namespace FieldTarget
open IsDedekindDomain NumberField Complex ERH.ExternalResearch
open scoped NumberField Classical ArithmeticFunction.vonMangoldt
noncomputable section

local notation "L23" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "RatPrime" => HeightOneSpectrum (𝓞 ℚ)

theorem innerTrace_eq_standard (g : InnerMotion.Perm3) :
    InnerMotion.trace g = s3StandardTrace g := rfl

theorem innerSign_eq_actual (σ : Gal(L23/ℚ)) :
    InnerMotion.sign (discriminant23GaloisPermutation σ) =
      discriminant23PermutationSign σ := rfl

theorem innerVariation_reads_quadratic (σ : Gal(L23/ℚ)) :
    InnerMotion.variation (discriminant23GaloisPermutation σ) = 0 ↔
      σ ∈ discriminant23QuadraticSubfield.fixingSubgroup := by
  have h := (InnerMotion.table (discriminant23GaloisPermutation σ)).2.2.2.1
  rw [innerSign_eq_actual] at h
  rw [← discriminant23_sign_eq_one_iff_fixes_quadratic]
  constructor <;> intro he <;> omega

theorem innerMotion_primePower (p : RatPrime) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(L23/ℚ)) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal)
    (k : ℕ) (hk : 0 < k) :
    let g := discriminant23GaloisPermutation (σ^k)
    fullHeatCoeff (p.asIdeal.absNorm^k) =
      Real.log p.asIdeal.absNorm *
        ((InnerMotion.centeredCycle g:ℝ)-(InnerMotion.sign g:ℝ)) := by
  dsimp only
  rw [fullHeatCoeff_trace p hp q P hq hP σ hσ k hk]
  change -Real.log p.asIdeal.absNorm *
    (s3StandardTrace (discriminant23GaloisPermutation (σ^k)):ℝ) = _
  rw [← innerTrace_eq_standard]
  have h : -(InnerMotion.trace (discriminant23GaloisPermutation (σ^k)):ℝ) =
      (InnerMotion.centeredCycle (discriminant23GaloisPermutation (σ^k)):ℝ) -
      (InnerMotion.sign (discriminant23GaloisPermutation (σ^k)):ℝ) := by
    exact_mod_cast InnerMotion.local_reconstruction (discriminant23GaloisPermutation (σ^k))
  rw [← h]
  ring

private theorem span_norm (p : ℕ) :
    (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem span_prime (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [span_norm]
  exact (Nat.prime_iff.mp hp).irreducible

private theorem span_ne_bot (p : ℕ) (hp : p.Prime) :
    Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := by
  intro h
  have hn := span_norm p
  rw [h,Ideal.absNorm_bot] at hn
  exact hp.ne_zero hn.symm

def innerRatPrime (p : ℕ) (hp : p.Prime) : RatPrime :=
  ⟨_,span_prime p hp,span_ne_bot p hp⟩

theorem innerRatPrime_norm (p : ℕ) (hp : p.Prime) :
    (innerRatPrime p hp).asIdeal.absNorm = p := span_norm p

structure InnerTower (n : ℕ) (hp : n.Prime) where
  lower : HeightOneSpectrum (𝓞 F23)
  upper : HeightOneSpectrum (𝓞 L23)
  lower_over : lower.asIdeal.LiesOver (innerRatPrime n hp).asIdeal
  upper_over : upper.asIdeal.LiesOver lower.asIdeal

def innerTower (n : ℕ) (hp : n.Prime) : InnerTower n hp :=
  let J := innerRatPrime n hp
  let Q := Classical.choice (inferInstance : Nonempty (J.asIdeal.primesOver (𝓞 F23)))
  let q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q.val,Q.property.1,Ideal.ne_bot_of_mem_primesOver J.ne_bot Q.property⟩
  let R := Classical.choice (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L23)))
  ⟨q,⟨R.val,R.property.1,Ideal.ne_bot_of_mem_primesOver q.ne_bot R.property⟩,
    Q.property.2,R.property.2⟩

def innerPrimeAction (n : ℕ) (hp : n.Prime) : InnerMotion.Perm3 :=
  discriminant23GaloisPermutation (discriminant23RationalFrobenius (innerTower n hp).upper)

theorem innerMotion_prime (n : ℕ) (hp : n.Prime) (h23 : n ≠ 23) :
    fullHeatCoeff n = Real.log n *
      ((InnerMotion.centeredCycle (innerPrimeAction n hp):ℝ) -
        (InnerMotion.sign (innerPrimeAction n hp):ℝ)) := by
  let J := innerRatPrime n hp
  let T := innerTower n hp
  have hNorm : J.asIdeal.absNorm = n := innerRatPrime_norm n hp
  have h := innerMotion_primePower J (hNorm.trans_ne h23)
    T.lower T.upper T.lower_over T.upper_over (discriminant23RationalFrobenius T.upper)
    (discriminant23RationalFrobenius_isArith T.upper) 1 (by decide)
  simpa only [pow_one,hNorm,innerPrimeAction,T] using h

def innerCycleCoeff (n : ℕ) : ℝ :=
  if h : n.Prime ∧ n ≠ 23 then Real.log n*(InnerMotion.centeredCycle (innerPrimeAction n h.1):ℝ)
  else 0

/-- Negative quadratic sign, with the exact exceptional coefficient at 23. -/
def innerCorrectionCoeff (n : ℕ) : ℝ :=
  if h : n.Prime ∧ n ≠ 23 then -Real.log n*(InnerMotion.sign (innerPrimeAction n h.1):ℝ)
  else if n=23 then -Real.log 23 else 0

theorem innerPrimeCoeff_split :
    gaussianPrimeCoeff = fun n => innerCycleCoeff n+innerCorrectionCoeff n := by
  funext n
  by_cases hp : n.Prime
  · by_cases hr : n=23
    · subst n
      have h := fullHeatCoeff_ramified (innerRatPrime 23 hp) (innerRatPrime_norm 23 hp) 1 (by decide)
      rw [innerRatPrime_norm,pow_one] at h
      simp [gaussianPrimeCoeff,innerCycleCoeff,innerCorrectionCoeff,hp,h]
    · rw [gaussianPrimeCoeff,ite_eq_left hp,innerMotion_prime n hp hr]
      simp only [innerCycleCoeff,innerCorrectionCoeff,dite_eq_left (And.intro hp hr)]
      ring
  · have hn : n≠23 := fun h => hp (h ▸ (by decide : Nat.Prime 23))
    simp [gaussianPrimeCoeff,innerCycleCoeff,innerCorrectionCoeff,hp,hn]

theorem innerCycleCoeff_bound (n : ℕ) :
    |innerCycleCoeff n| ≤ 2*Λ n := by
  unfold innerCycleCoeff
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h.1,abs_mul,
      abs_of_nonneg (Real.log_natCast_nonneg n)]
    have hh : |(InnerMotion.centeredCycle (innerPrimeAction n h.1):ℝ)| ≤ 2 := by
      exact_mod_cast InnerMotion.common_bound (innerPrimeAction n h.1)
    nlinarith only [mul_le_mul_of_nonneg_left hh (Real.log_natCast_nonneg n)]
  · simp
    positivity

theorem innerCorrectionCoeff_bound (n : ℕ) :
    |innerCorrectionCoeff n| ≤ Λ n := by
  unfold innerCorrectionCoeff
  split_ifs with h hr
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h.1,abs_mul,abs_neg,
      abs_of_nonneg (Real.log_natCast_nonneg n)]
    have hh : |(InnerMotion.sign (innerPrimeAction n h.1):ℝ)| = 1 := by
      exact_mod_cast InnerMotion.sign_abs (innerPrimeAction n h.1)
    rw [hh,mul_one]
  · subst n
    rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 23),abs_neg,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    norm_num
  · simpa using ArithmeticFunction.vonMangoldt_nonneg (n := n)

private theorem mangoldt_majorant_summable (b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, |b n| ≤ C*Λ n) : LSeriesSummable (fun n => (b n:ℂ)) 2 := by
  have hs : LSeriesSummable (fun n => (C:ℂ)*(Λ n:ℂ)) 2 := by
    simpa only [Pi.smul_apply,smul_eq_mul] using
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : 1 < (2:ℂ).re)).smul (C:ℂ)
  rw [LSeriesSummable,← summable_norm_iff] at hs ⊢
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  apply LSeries.norm_term_le
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] using hb n

theorem innerCycle_summable : LSeriesSummable (fun n => (innerCycleCoeff n:ℂ)) 2 :=
  mangoldt_majorant_summable _ 2 (by norm_num) innerCycleCoeff_bound

theorem innerCorrection_summable : LSeriesSummable (fun n => (innerCorrectionCoeff n:ℂ)) 2 :=
  mangoldt_majorant_summable _ 1 (by norm_num)
    (fun n => by simpa only [one_mul] using innerCorrectionCoeff_bound n)

theorem innerGaussian_split (u : ℝ) :
    logGaussian gaussianPrimeCoeff u =
      logGaussian innerCycleCoeff u + logGaussian innerCorrectionCoeff u := by
  rw [innerPrimeCoeff_split]
  exact logGaussian_add_of_lseries innerCycle_summable innerCorrection_summable u

/-- Once the quadratic correction is controlled at every positive
exponential rate, the remaining signed area criterion is exactly the
centered three-cycle criterion. -/
theorem innerCycle_area_equiv
    (hQ : ∀ ε : ℝ, 0 < ε → ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      |logGaussian innerCorrectionCoeff u| ≤ C*Real.exp (ε*u)) :
    GaussianAreaBudget gaussianPrimeCoeff ↔ GaussianAreaBudget innerCycleCoeff := by
  have hP := (gaussian_prime_hasSum (by norm_num : 1 < (2:ℂ).re)).LSeriesSummable
  have hE (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      |logGaussian gaussianPrimeCoeff u-logGaussian innerCycleCoeff u| ≤ C*Real.exp (ε*u) := by
    obtain ⟨C,hC,h⟩ := hQ ε hε
    refine ⟨C,hC,fun u hu => ?_⟩
    rw [innerGaussian_split,add_sub_cancel_left]
    exact h u hu
  have hE' (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      |logGaussian innerCycleCoeff u-logGaussian gaussianPrimeCoeff u| ≤ C*Real.exp (ε*u) := by
    obtain ⟨C,hC,h⟩ := hE ε hε
    exact ⟨C,hC,fun u hu => by rw [abs_sub_comm]; exact h u hu⟩
  exact ⟨gaussian_area_transfer innerCycle_summable hP hE',
    gaussian_area_transfer hP innerCycle_summable hE⟩

theorem classFold_ne_zero_of_innerCycleArea
    (hQ : ∀ ε : ℝ, 0 < ε → ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      |logGaussian innerCorrectionCoeff u| ≤ C*Real.exp (ε*u))
    (h : GaussianAreaBudget innerCycleCoeff)
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re < 1) :
    discriminant23CharacterFold w ≠ 0 :=
  classFold_ne_zero_of_primeGaussianArea ((innerCycle_area_equiv hQ).mpr h) hlo hhi

end
end FieldTarget

#print axioms FieldTarget.innerTrace_eq_standard
#print axioms FieldTarget.innerSign_eq_actual
#print axioms FieldTarget.innerVariation_reads_quadratic
#print axioms FieldTarget.innerMotion_primePower
#print axioms FieldTarget.innerRatPrime_norm
#print axioms FieldTarget.innerMotion_prime
#print axioms FieldTarget.innerPrimeCoeff_split
#print axioms FieldTarget.innerCycleCoeff_bound
#print axioms FieldTarget.innerCorrectionCoeff_bound
#print axioms FieldTarget.innerCycle_summable
#print axioms FieldTarget.innerCorrection_summable
#print axioms FieldTarget.innerGaussian_split
#print axioms FieldTarget.innerCycle_area_equiv
#print axioms FieldTarget.classFold_ne_zero_of_innerCycleArea
