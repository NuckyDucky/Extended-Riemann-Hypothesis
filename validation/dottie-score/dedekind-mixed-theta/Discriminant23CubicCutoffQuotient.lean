import Discriminant23CubicRootTrace
import PolynomialCutoffPrimePowers

/-! The sextic's signed cutoff ratio is the rational modulus divided by
one quotient of the rank-three order defined by the cubic. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField Polynomial RampPrimeWindow Set
open scoped Classical
open private cubic cubic_map cubic_monic cubic_separable from Discriminant23FactorialSplitMask
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private def cutoffPrimes (x : ℝ) : Finset ℕ :=
  (range (⌊2 * x⌋₊ + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 23)

private abbrev cutoffOrder (x : ℝ) : ℕ := ⌊x / 2⌋₊

private def cutoffExponent (x : ℝ) (p : ℕ) : ℕ :=
  ⌊(2 * (cutoffOrder x : ℝ)) * twoCutoffWeight (x / p)⌋₊

private theorem cutoffExponent_le (x : ℝ) (p : ℕ) : cutoffExponent x p ≤ cutoffOrder x := by
  have h := mul_le_mul_of_nonneg_left (twoCutoffWeight_bounds (x / p)).2
    (show 0 ≤ (2 * (cutoffOrder x : ℝ)) by positivity)
  have h' := Nat.floor_mono (h.trans_eq (by ring :
    (2 * (cutoffOrder x : ℝ)) * (1 / 2) = (cutoffOrder x : ℝ)))
  simpa only [cutoffExponent, Nat.floor_natCast] using h'

private theorem cutoffOrder_le (x : ℝ) (hx : 0 ≤ x) : 2 * (cutoffOrder x : ℝ) ≤ x := by
  have h := Nat.floor_le (show 0 ≤ x / 2 by linarith)
  change (cutoffOrder x : ℝ) ≤ x / 2 at h
  linarith

private theorem not_dvd_one_of_mem (x : ℝ) (p : ℕ) (hp : p ∈ cutoffPrimes x) : ¬ p ∣ 1 :=
  fun h ↦ (mem_filter.mp hp).2.1.ne_one (Nat.dvd_one.mp h)

/-- The comparison now uses all rational primes in the cutoff except the
ramified prime, with no condition on splitting in the quadratic field. -/
def cubicCutoffModulus (x : ℝ) : ℕ := factorialTwoCutoffIndex (cutoffPrimes x) 1 (cutoffOrder x) x

theorem cubicCutoffModulus_eq_product {x : ℝ} (hx : 0 ≤ x) :
    cubicCutoffModulus x = ∏ p ∈ cutoffPrimes x, p ^ cutoffExponent x p := by
  rw [cubicCutoffModulus, factorialTwoCutoffIndex_eq_product (cutoffPrimes x)
    (fun _ h ↦ (mem_filter.mp h).2.1) 1 (cutoffOrder x) (cutoffOrder_le x hx),
    filter_eq_self.mpr (not_dvd_one_of_mem x)]
  rfl

private def cubicCutoffIdeal (x : ℝ) : Ideal ℤ[X] :=
  Ideal.span ({cubic ℤ, (cutoffFallingPolynomial ⌊2 * x⌋₊) ^ cutoffOrder x} : Set ℤ[X])

/-- The quotient by the cubic, the powered falling factorial, and the
single integer cutoff modulus. -/
def cubicCutoffQuotientIndex (x : ℝ) : ℕ :=
  let A := ℤ[X] ⧸ cubicCutoffIdeal x
  Nat.card (A ⧸ Ideal.span ({(cubicCutoffModulus x : A)} : Set A))

theorem cubicCutoffQuotientIndex_eq_product {x : ℝ} (hx : 0 ≤ x) :
    cubicCutoffQuotientIndex x =
      ∏ p ∈ cutoffPrimes x, p ^ (cutoffExponent x p * discriminant23CubicRootCount p) := by
  let J := cubicCutoffIdeal x
  let A := ℤ[X] ⧸ J
  let e := cutoffExponent x
  let S := cutoffPrimes x
  let b := cutoffOrder x
  let m : ℕ := ⌊2 * x⌋₊
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2.1
  have hPair : Pairwise (fun p q : ↥S ↦ (p.val ^ e p.val).Coprime (q.val ^ e q.val)) := by
    intro p q h
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hPrime p p.property) (hPrime q q.property)).mpr
      (fun he ↦ h (Subtype.ext he)))
  unfold cubicCutoffQuotientIndex
  rw [cubicCutoffModulus_eq_product hx, card_quotient_coprime_product A S (fun p ↦ p ^ e p) hPair]
  apply prod_congr rfl
  intro p hp
  by_cases hp0 : e p = 0
  · simp only [e, hp0, pow_zero, zero_mul, Nat.cast_one, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Nat.card_unique
  have hE : 0 < e p := Nat.pos_of_ne_zero hp0
  have h23 : p ≠ 23 := (mem_filter.mp hp).2.2
  have hpm : p ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  let hP : Fact p.Prime := ⟨hPrime p hp⟩
  let hQ : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let z := Int.castRingHom (ZMod (p ^ e p))
  have hMap : J.map (Polynomial.mapRingHom z) =
      Ideal.span ({(cubic ℤ).map z, ((cutoffFallingPolynomial m).map z) ^ b} : Set (ZMod (p ^ e p))[X]) := by
    simp only [J, cubicCutoffIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_pow]
    rfl
  rw [Nat.card_congr (polynomialQuotientReduction J (p ^ e p)).toEquiv, hMap]
  have hSep : ((cubic ℤ).map (Int.castRingHom (ZMod p))).Separable := by
    rw [cubic_map]
    exact cubic_separable _ (ZMod.prime_ne_zero p 23 h23)
  rw [card_poly_cutoff_quotient_prime_power hE (cutoffExponent_le x p) hpm (cubic_monic ℤ) hSep,
    ← pow_mul, discriminant23CubicRootCount, dite_eq_left (hPrime p hp), cubic_map]

private theorem cutoffPrimes_filter_eq_split (x : ℝ) :
    relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊ =
      (cutoffPrimes x).filter (fun p ↦ rationalPrimeSplitsCompletely F23 p) := by
  apply Finset.ext
  intro p
  rw [cutoffPrimes, relativeGoodSplitPrimes, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter, relativeGoodPrime]
  constructor
  · rintro ⟨hr, ⟨hp, hF, _⟩, hs⟩
    have h23 : p ≠ 23 := by
      intro h
      subst p
      apply hF
      rw [discriminant23_quadratic_discriminant]
      norm_num
    exact ⟨⟨hr, hp, h23⟩, hs⟩
  · rintro ⟨⟨hr, hp, h23⟩, hs⟩
    exact ⟨hr, ⟨hp, discriminant23_not_dvd_discr hp h23⟩, hs⟩

private theorem cubicCutoffQuotientIndex_cross_product {x : ℝ} (hx : 0 ≤ x) :
    let B := relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊
    let d := factorialRemainderContent ⌊2 * x⌋₊
    let A := factorialTwoCutoffIndex B 1 (cutoffOrder x) x
    let N := factorialTwoCutoffIndex B d (cutoffOrder x) x
    cubicCutoffModulus x * A ^ 2 = cubicCutoffQuotientIndex x * N ^ 3 := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let B := relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊
  let S := cutoffPrimes x
  let e := cutoffExponent x
  let d := factorialRemainderContent ⌊2 * x⌋₊
  let A := factorialTwoCutoffIndex B 1 (cutoffOrder x) x
  let N := factorialTwoCutoffIndex B d (cutoffOrder x) x
  let base (p : ℕ) := rationalPrimeSplitsCompletely F23 p
  let top (p : ℕ) := rationalPrimeSplitsCompletely L23 p
  have hP (p : ℕ) (hp : p ∈ B) : p.Prime := (mem_filter.mp hp).2.1.1
  have hB : B = S.filter base := cutoffPrimes_filter_eq_split x
  have hMask : B.filter (fun p ↦ ¬ p ∣ d) = S.filter (fun p ↦ base p ∧ ¬ top p) := by
    ext p
    have h : ∀ hp : p ∈ B, p ∣ d ↔ top p := discriminant23_cutoff_split_mask x p
    constructor
    · intro hp
      have hF := mem_filter.mp hp
      have hG := mem_filter.mp (hB ▸ hF.1)
      exact mem_filter.mpr ⟨hG.1, hG.2, fun hi ↦ hF.2 ((h hF.1).mpr hi)⟩
    · intro hp
      have hf := mem_filter.mp hp
      have hb : p ∈ B := hB.symm ▸ mem_filter.mpr ⟨hf.1, hf.2.1⟩
      exact mem_filter.mpr ⟨hb, fun hi ↦ hf.2.2 ((h hb).mp hi)⟩
  have hR := cutoffOrder_le x hx
  have hA : A = ∏ p ∈ S, if base p then p ^ e p else 1 := by
    change factorialTwoCutoffIndex B 1 (cutoffOrder x) x = _
    have hf : B.filter (fun p ↦ ¬ p ∣ (1 : ℕ)) = B :=
      filter_eq_self.mpr fun p hp hd ↦ (hP p hp).ne_one (Nat.dvd_one.mp hd)
    rw [factorialTwoCutoffIndex_eq_product B hP 1 (cutoffOrder x) hR, hf, hB, prod_filter]
    rfl
  have hN : N = ∏ p ∈ S, if base p ∧ ¬ top p then p ^ e p else 1 := by
    change factorialTwoCutoffIndex B d (cutoffOrder x) x = _
    rw [factorialTwoCutoffIndex_eq_product B hP d (cutoffOrder x) hR, hMask, prod_filter]
    rfl
  change cubicCutoffModulus x * A ^ 2 = cubicCutoffQuotientIndex x * N ^ 3
  rw [cubicCutoffModulus_eq_product hx, cubicCutoffQuotientIndex_eq_product hx, hA, hN,
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hPrime := (mem_filter.mp hp).2.1
  have h23 := (mem_filter.mp hp).2.2
  have hD := discriminant23_not_dvd_discr hPrime h23
  have hRoots : (discriminant23CubicRootCount p : ℤ) =
      1 + 3 * (if top p then 1 else 0) - (if base p then 1 else 0) :=
    discriminant23CubicRootCount_eq_split_indicators hPrime h23
  by_cases hTop : top p
  · have hBase : base p := rationalPrimeSplitsCompletely_of_tower F23 L23 hPrime hD.1 hD.2 hTop
    have hRoot3 : discriminant23CubicRootCount p = 3 := by
      simp only [hTop, hBase, ite_true] at hRoots
      norm_num at hRoots
      exact_mod_cast hRoots
    simp only [hBase, hTop, ite_true, not_true_eq_false, and_false, ite_false, one_pow, mul_one, hRoot3]
    rw [← pow_mul, ← pow_add, show e p + e p * 2 = e p * 3 by omega]
  · by_cases hBase : base p
    · have hRoot0 : discriminant23CubicRootCount p = 0 := by
        simp only [hTop, hBase, ite_true, ite_false] at hRoots
        norm_num at hRoots
        exact_mod_cast hRoots
      simp only [hBase, hTop, ite_true, not_false_eq_true, and_self, hRoot0, mul_zero, pow_zero, one_mul]
      exact (pow_succ' (p ^ e p) 2).symm
    · have hRoot1 : discriminant23CubicRootCount p = 1 := by
        simp only [hTop, hBase, ite_false] at hRoots
        norm_num at hRoots
        exact_mod_cast hRoots
      simp [hBase, hRoot1]

/-- Exact agreement of the three-coordinate quotient and the original
two-index expression, including the cutoff floors. -/
theorem discriminant23CutoffIndexRatio_eq_cubic_quotient {x : ℝ} (hx : 0 ≤ x) :
    discriminant23CutoffIndexRatio x = (cubicCutoffModulus x : ℝ) / cubicCutoffQuotientIndex x := by
  let B := relativeGoodSplitPrimes F23 L23 ⌊2 * x⌋₊
  let b := cutoffOrder x
  let D := factorialRemainderContent ⌊2 * x⌋₊
  let A := factorialTwoCutoffIndex B 1 b x
  let N := factorialTwoCutoffIndex B D b x
  have hA : 0 < A := by
    unfold A
    rw [factorialTwoCutoffIndex_eq_product B (fun _ h ↦ (mem_filter.mp h).2.1.1) 1 b (cutoffOrder_le x hx)]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp (mem_filter.mp hp).1).2.1.1.pos) _
  have hQ : 0 < cubicCutoffQuotientIndex x := by
    rw [cubicCutoffQuotientIndex_eq_product hx]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp hp).2.1.pos) _
  change (N : ℝ) ^ 3 / (A : ℝ) ^ 2 = (cubicCutoffModulus x : ℝ) / cubicCutoffQuotientIndex x
  apply (div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hA.ne')) (Nat.cast_ne_zero.mpr hQ.ne')).mpr
  have h := cubicCutoffQuotientIndex_cross_product hx
  change cubicCutoffModulus x * A ^ 2 = cubicCutoffQuotientIndex x * N ^ 3 at h
  exact_mod_cast (mul_comm (N ^ 3) (cubicCutoffQuotientIndex x)).trans h.symm

/-- The remaining signed bound for the sextic can be written as a lower
bound on one cubic quotient index. -/
theorem discriminant23RH_of_cubic_cutoff_quotient_bound
    (hDirichlet : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hBound : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
        let x := Real.exp u
        Real.log (cubicCutoffModulus x) - Real.log (cubicCutoffQuotientIndex x) ≤
          (⌊x / 2⌋₊ : ℝ) * (C * Real.exp ((1 / 2 + ε) * u))) : DedekindZetaRH L23 := by
  apply discriminant23RH_of_cutoff_index_ratio_bound hDirichlet
  intro ε hε
  obtain ⟨δ, hδ, C, hC, hWindows⟩ := hBound ε hε
  refine ⟨δ, hδ, C, hC, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hW⟩ := hWindows (max U₀ (Real.log 2))
  refine ⟨U, (le_max_left _ _).trans hU, fun u hu ↦ ?_⟩
  have hx : 0 < Real.exp u := Real.exp_pos _
  have hx₂ : (2 : ℝ) ≤ Real.exp u := calc
    _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((le_max_right _ _).trans (hU.trans hu.1))
  have hb : 0 < (⌊Real.exp u / 2⌋₊ : ℝ) := Nat.cast_pos.mpr
    ((Nat.le_floor_iff (by positivity)).2 (by push_cast; linarith) : 1 ≤ cutoffOrder (Real.exp u))
  have hM : 0 < cubicCutoffModulus (Real.exp u) := by
    rw [cubicCutoffModulus_eq_product hx.le]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp hp).2.1.pos) _
  have hD : 0 < cubicCutoffQuotientIndex (Real.exp u) := by
    rw [cubicCutoffQuotientIndex_eq_product hx.le]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp hp).2.1.pos) _
  rw [discriminant23CutoffIndexRatio_eq_cubic_quotient hx.le,
    Real.log_div (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hD.ne'), div_le_iff₀ hb,
    mul_comm (C * Real.exp ((1 / 2 + ε) * u))]
  exact hW u hu

#print axioms cubicCutoffModulus_eq_product
#print axioms cubicCutoffQuotientIndex_eq_product
#print axioms discriminant23CutoffIndexRatio_eq_cubic_quotient
#print axioms discriminant23RH_of_cubic_cutoff_quotient_bound

end
end SuperZetaResearch.Discriminant23SplitMass
