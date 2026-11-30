import Discriminant23CubicCutoffQuotient

/-! Two scalar gcds compute the cubic index. The first detects at least
one root modulo a prime, and the second detects three distinct roots. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField Polynomial RampPrimeWindow Set
open scoped Classical
open private cubic cubic_monic from Discriminant23FactorialSplitMask
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
open private sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private cutoffPrimes cutoffOrder cutoffExponent cutoffExponent_le
  from Discriminant23CubicCutoffQuotient
open private factorization_prime_powers from FactorialTwoCutoffIndex

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Absolute values of the cubic at the consecutive integer sites. -/
def cubicCutoffValueProduct (m : ℕ) : ℕ :=
  ∏ j ∈ range m, ((j : ℤ) ^ 3 - j - 1).natAbs

theorem dvd_cubicCutoffValueProduct_iff {p m : ℕ} (hp : p.Prime) (hpm : p ≤ m) :
    p ∣ cubicCutoffValueProduct m ↔ 0 < discriminant23CubicRootCount p := by
  let : Fact p.Prime := ⟨hp⟩
  have hEval (j : ℕ) :
      p ∣ ((j : ℤ) ^ 3 - j - 1).natAbs ↔ (cubic (ZMod p)).IsRoot (j : ZMod p) := by
    have hD : p ∣ ((j : ℤ) ^ 3 - j - 1).natAbs ↔ (p : ℤ) ∣ (j : ℤ) ^ 3 - j - 1 := by
      simpa only [Int.natAbs_natCast] using
        (Int.natAbs_dvd_natAbs : (p : ℤ).natAbs ∣ ((j : ℤ) ^ 3 - j - 1).natAbs ↔
          (p : ℤ) ∣ (j : ℤ) ^ 3 - j - 1)
    rw [hD, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [IsRoot, cubic]
  rw [cubicCutoffValueProduct, hp.prime.dvd_finsetProd_iff,
    discriminant23CubicRootCount, dite_eq_left hp, Finset.card_pos]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨(j : ZMod p), Multiset.mem_toFinset.mpr
      ((mem_roots (cubic_monic _).ne_zero).mpr ((hEval j).mp hj))⟩
  · rintro ⟨a, ha⟩
    have hRoot := (mem_roots (cubic_monic _).ne_zero).mp (Multiset.mem_toFinset.mp ha)
    exact ⟨a.val, mem_range.mpr (a.val_lt.trans_le hpm),
      (hEval a.val).mpr (by rwa [ZMod.natCast_zmod_val])⟩

private theorem gcd_cutoffModulus_pow_eq_product {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    (cubicCutoffModulus x).gcd (y ^ cutoffOrder x) =
      ∏ p ∈ (cutoffPrimes x).filter (fun p ↦ p ∣ y), p ^ cutoffExponent x p := by
  let S := cutoffPrimes x
  let e := cutoffExponent x
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2.1
  by_cases hy : y = 0
  · subst y
    by_cases hb : cutoffOrder x = 0
    · have he (p : ℕ) : cutoffExponent x p = 0 := Nat.eq_zero_of_le_zero
        (hb ▸ cutoffExponent_le x p)
      simp [hb, he]
    · simp [zero_pow hb, cubicCutoffModulus_eq_product hx]
  have hM : 0 < cubicCutoffModulus x := by
    rw [cubicCutoffModulus_eq_product hx]
    exact prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
  have hR : 0 < ∏ p ∈ S.filter (fun p ↦ p ∣ y), p ^ e p :=
    prod_pos fun p hp ↦ pow_pos (hS p (mem_filter.mp hp).1).pos _
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ hM).ne' hR.ne'
  intro p
  rw [Nat.factorization_gcd hM.ne' (pow_ne_zero _ hy), Finsupp.inf_apply,
    cubicCutoffModulus_eq_product hx, factorization_prime_powers hS e,
    factorization_prime_powers (fun q hq ↦ hS q (mem_filter.mp hq).1) e,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
  by_cases hp : p ∈ S
  · by_cases hd : p ∣ y
    · have h := ((hS p hp).dvd_iff_one_le_factorization hy).mp hd
      have hBe : e p ≤ cutoffOrder x * y.factorization p := (cutoffExponent_le x p).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (cutoffOrder x) h)
      simp [S, hp, hd, min_eq_left hBe]
    · simp [S, hp, hd, Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [S, hp]

/-- The quotient index uses the cubic value product and the content of
the unpowered falling-factorial remainder. -/
def cubicCutoffGcdIndex (x : ℝ) : ℕ :=
  let M := cubicCutoffModulus x
  let m := ⌊2 * x⌋₊
  let b := cutoffOrder x
  M.gcd (cubicCutoffValueProduct m ^ b) * (M.gcd (factorialRemainderContent m ^ b)) ^ 2

theorem cubicCutoffQuotientIndex_eq_gcd_index {x : ℝ} (hx : 0 ≤ x) :
    cubicCutoffQuotientIndex x = cubicCutoffGcdIndex x := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  rw [cubicCutoffQuotientIndex_eq_product hx, cubicCutoffGcdIndex,
    gcd_cutoffModulus_pow_eq_product hx, gcd_cutoffModulus_pow_eq_product hx,
    prod_filter, prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hPrime := (mem_filter.mp hp).2.1
  have h23 := (mem_filter.mp hp).2.2
  have hpm := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  have hD := discriminant23_not_dvd_discr hPrime h23
  have hN := dvd_cubicCutoffValueProduct_iff hPrime hpm
  have hC : p ∣ factorialRemainderContent ⌊2 * x⌋₊ ↔ rationalPrimeSplitsCompletely L23 p :=
    (dvd_factorialRemainderContent_iff hPrime h23 hpm).trans
      (sexticSplit_iff_inertiaDegIn hPrime hD.2).symm
  have h := discriminant23CubicRootCount_eq_split_indicators hPrime h23
  simp only [hN, hC]
  by_cases ht : rationalPrimeSplitsCompletely L23 p
  · have hb := rationalPrimeSplitsCompletely_of_tower F23 L23 hPrime hD.1 hD.2 ht
    have hr : discriminant23CubicRootCount p = 3 := by
      simp only [ht, hb, ite_true] at h
      norm_num at h
      exact_mod_cast h
    simp only [hr, ht, ite_true, Nat.zero_lt_succ]
    exact (pow_mul _ _ _).trans (pow_succ' _ _)
  · by_cases hb : rationalPrimeSplitsCompletely F23 p
    · have hr : discriminant23CubicRootCount p = 0 := by
        simp only [ht, hb, ite_true, ite_false] at h
        norm_num at h
        exact_mod_cast h
      simp [hr, ht]
    · have hr : discriminant23CubicRootCount p = 1 := by
        simp only [ht, hb, ite_false] at h
        norm_num at h
        exact_mod_cast h
      simp [hr, ht]

theorem discriminant23CutoffIndexRatio_eq_cubic_gcd {x : ℝ} (hx : 0 ≤ x) :
    discriminant23CutoffIndexRatio x = (cubicCutoffModulus x : ℝ) / cubicCutoffGcdIndex x := by
  rw [discriminant23CutoffIndexRatio_eq_cubic_quotient hx, cubicCutoffQuotientIndex_eq_gcd_index hx]

theorem discriminant23RH_of_cubic_gcd_bound
    (hDirichlet : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hBound : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
        let x := Real.exp u
        Real.log (cubicCutoffModulus x) - Real.log (cubicCutoffGcdIndex x) ≤
          (⌊x / 2⌋₊ : ℝ) * (C * Real.exp ((1 / 2 + ε) * u))) : DedekindZetaRH L23 := by
  apply discriminant23RH_of_cubic_cutoff_quotient_bound hDirichlet
  intro ε hε
  obtain ⟨δ, hδ, C, hC, h⟩ := hBound ε hε
  refine ⟨δ, hδ, C, hC, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hW⟩ := h U₀
  refine ⟨U, hU, fun u hu ↦ ?_⟩
  dsimp only
  rw [cubicCutoffQuotientIndex_eq_gcd_index (Real.exp_pos u).le]
  exact hW u hu

#print axioms dvd_cubicCutoffValueProduct_iff
#print axioms cubicCutoffQuotientIndex_eq_gcd_index
#print axioms discriminant23CutoffIndexRatio_eq_cubic_gcd
#print axioms discriminant23RH_of_cubic_gcd_bound

end
end SuperZetaResearch.Discriminant23SplitMass
