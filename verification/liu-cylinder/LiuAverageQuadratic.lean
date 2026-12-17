import LiuAverageProduct
import LiuAverageCharacter
import DedekindDiscriminant23Quadratic
import Mathlib.RingTheory.Localization.Integral

/-!
The quadratic subfield of the splitting field of X³ − X − 1.
We identify the cylinder's complete splitting test with a real Dirichlet
character away from a fixed finite set. The Gaussian estimates below
therefore concern the actual primes of that field.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open NumberField Polynomial Finset LiuPrime Filter Topology
open scoped NumberField Classical

abbrev Base23 := ↥discriminant23QuadraticSubfield

local instance : Algebra.IsQuadraticExtension ℚ Base23 :=
  ⟨discriminant23QuadraticSubfield_finrank⟩

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def gen23 : Base23 :=
  discriminant23QuadraticEquiv (AdjoinRoot.root discriminant23Quadratic)

theorem gen23_sq : gen23 ^ 2 + 23 = 0 := by
  have h := AdjoinRoot.aeval_eq (f := discriminant23Quadratic) discriminant23Quadratic
  rw [AdjoinRoot.mk_self] at h
  have h0 : (AdjoinRoot.root discriminant23Quadratic)^2 + 23 = 0 := by
    change aeval (AdjoinRoot.root discriminant23Quadratic) (X^2 + C (23 : ℚ)) = 0 at h
    simpa only [map_add,map_pow,aeval_X,aeval_C,map_ofNat] using h
  simpa only [gen23,map_add,map_pow,map_ofNat,map_zero] using
    congrArg discriminant23QuadraticEquiv h0

def integer23 : 𝓞 Base23 :=
  ⟨gen23, show IsIntegral ℤ gen23 from
    ⟨X^2 + C 23, monic_X_pow_add_C _ (by decide : 2 ≠ 0), by simpa using gen23_sq⟩⟩

theorem integer23_minpoly : minpoly ℤ integer23 = X^2 + C 23 := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ Base23 integer23.isIntegral]
  have hm : discriminant23Quadratic.Monic := monic_X_pow_add_C _ (by decide : 2 ≠ 0)
  have he : aeval (algebraMap (𝓞 Base23) Base23 integer23) discriminant23Quadratic = 0 := by
    change aeval gen23 _ = 0
    simpa [discriminant23Quadratic] using gen23_sq
  rw [← minpoly.eq_of_irreducible_of_monic discriminant23Quadratic_irreducible he hm]
  rw [Polynomial.map_add,Polynomial.map_pow,map_C,map_X,map_ofNat]
  rfl

theorem gen23_adjoin : Algebra.adjoin ℚ ({gen23} : Set Base23) = ⊤ := by
  let e := discriminant23QuadraticEquiv.toAlgHom
  have h := e.map_adjoin {AdjoinRoot.root discriminant23Quadratic}
  have hx : Algebra.adjoin ℚ ({AdjoinRoot.root discriminant23Quadratic} :
      Set Discriminant23QuadraticField) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  erw [hx,Set.image_singleton] at h
  have he : (⊤ : Subalgebra ℚ Discriminant23QuadraticField).map e = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x,hx⟩ := discriminant23QuadraticEquiv.surjective y
    exact ⟨x,by trivial,hx⟩
  exact h.symm.trans he

/-- The denominator argument from the project's DedekindIntegralGenerator,
specialized here to use our specified generator. -/
private theorem generator_exponent_pos (K : Type) [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ ({((θ : 𝓞 K) : K)} : Set K) = ⊤) :
    0 < RingOfIntegers.exponent θ := by
  classical
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hDenom (y : 𝓞 K) : ∃ d : ℤ, d ≠ 0 ∧ d • y ∈ A := by
    have hy : (y : K) ∈ Algebra.adjoin ℚ ({(θ : K)} : Set K) := hθ ▸ by trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, hP⟩ := hy
    let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
    obtain ⟨d, hd, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
    refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    have hMaps : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) =
        (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) :=
      (IsScalarTower.algebraMap_eq ℤ ℚ K).symm.trans (IsScalarTower.algebraMap_eq ℤ (𝓞 K) K)
    have hEval : aeval θ q = d • y := by
      apply RingOfIntegers.coe_injective
      have hP' : aeval (algebraMap (𝓞 K) K θ) P = algebraMap (𝓞 K) K y := hP
      rw [map_aeval_eq_aeval_map hMaps, show q.map (algebraMap ℤ ℚ) = d • P from hq,
        map_zsmul, hP', map_zsmul]
    rw [← hEval]
    exact aeval_mem_adjoin_singleton ℤ θ
  let b := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let : Fintype ι := Fintype.ofFinite _
  choose d hd0 hd using fun i : ι ↦ hDenom (b i)
  let D : ℤ := ∏ i : ι, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd0 i
  have hAll (y : 𝓞 K) : D • y ∈ A := by
    rw [← b.sum_repr y, Finset.smul_sum]
    apply Subalgebra.sum_mem
    intro i _
    obtain ⟨q, hq⟩ : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [smul_comm D (b.repr y i), hq, mul_comm (d i) q, mul_smul]
    exact A.smul_mem (A.smul_mem (hd i) q) (b.repr y i)
  have hC : D ∈ (conductor ℤ θ).under ℤ := by
    change algebraMap ℤ (𝓞 K) D ∈ conductor ℤ θ
    apply mem_conductor_iff.mpr
    intro y
    simpa only [Algebra.smul_def] using hAll y
  have hCne : (conductor ℤ θ).under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hC
    exact hD hC
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hCne)

theorem integer23_pos : 0 < RingOfIntegers.exponent integer23 :=
  generator_exponent_pos Base23 integer23 gen23_adjoin

private theorem legendreSym_neg_twenty_three {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p := by
  have hp : p.Prime := Fact.out
  have hRec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) h2
  simp only [Nat.cast_ofNat] at hRec
  rw [legendreSym.at_neg h2, hRec, ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr h2)]
  norm_num only [show 23 / 2 = 11 by decide, pow_mul, show (-1 : ℤ) ^ 11 = -1 by decide]
  rw [← mul_assoc, ← mul_pow]
  simp

theorem split_iff_23 (p : Nat.Primes) (hp : exceptions Base23 integer23 + 23 < p.val) :
    Split Base23 p ↔ legendreSym 23 p.val = 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have h23 : p.val ≠ 23 := by omega
  have hn : ((-23 : ℤ) : ZMod p.val) ≠ 0 := by
    simpa only [Int.cast_neg,Int.cast_ofNat,neg_ne_zero,Nat.cast_ofNat] using
      ZMod.prime_ne_zero p.val 23 h23
  rw [split_iff_root Base23 integer23 integer23_pos p (by omega),integer23_minpoly,
    ← legendreSym_neg_twenty_three (p := p.val) (by omega),legendreSym.eq_one_iff _ hn]
  rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C]
  refine exists_congr fun t => ?_
  rw [IsRoot,eval_add,eval_pow,eval_X,eval_C,map_ofNat,Int.cast_neg,Int.cast_ofNat,
    sq,← eq_neg_iff_add_eq_zero,eq_comm]

def chi23 : DirichletCharacter ℂ 23 :=
  (quadraticChar (ZMod 23)).ringHomComp (Int.castRingHom ℂ)

theorem chi23_ne_one : chi23 ≠ 1 := by
  intro h
  have h' := (MulChar.ringHomComp_eq_one_iff
    (f := Int.castRingHom ℂ) Int.cast_injective).mp h
  exact quadraticChar_ne_one (by norm_num [ZMod.ringChar_zmod_n]) h'

def sign23 (n : ℕ) : ℝ := legendreSym 23 n

theorem sign23_character (n : ℕ) : (sign23 n : ℂ) = chi23 n := by
  rw [sign23,Complex.ofReal_intCast,← Int.cast_natCast n]
  rfl

theorem sign23_abs (n : ℕ) : |sign23 n| ≤ 1 := by
  by_cases h : ((n:ℤ) : ZMod 23) = 0
  · simp [sign23,(legendreSym.eq_zero_iff 23 _).mpr h]
  rcases legendreSym.eq_one_or_neg_one 23 h with h' | h' <;> simp [sign23,h']

def quadraticFactor : ℝ := -theta / (2-theta)

theorem quadraticFactor_abs : |quadraticFactor| ≤ 1 := by
  obtain ⟨ht,hu⟩ := LiuDifference.theta_range
  have hh : 0 < 2-theta := by linarith
  rw [quadraticFactor,abs_div,abs_neg,abs_of_pos ht,abs_of_pos hh,div_le_iff₀ hh]
  linarith

theorem ratio23 (p : Nat.Primes) (hp : exceptions Base23 integer23 + 23 < p.val) :
    ratio Base23 p = 1 + quadraticFactor * sign23 p.val := by
  have hn : ((p.val : ℤ) : ZMod 23) ≠ 0 := by
    rw [Int.cast_natCast]
    let : Fact p.val.Prime := ⟨p.property⟩
    exact ZMod.prime_ne_zero 23 _ (by omega)
  have hd : Module.finrank ℚ Base23 = 2 := discriminant23QuadraticSubfield_finrank
  have ht := LiuDifference.theta_range.2
  have ha : 0 < 2-theta := by linarith
  have hb : 0 < 1-theta/2 := by linarith
  rw [ratio,split_iff_23 p hp,hd,quadraticFactor,sign23]
  rcases legendreSym.eq_one_or_neg_one 23 hn with h | h <;> norm_num [h] <;>
    field_simp <;> ring

theorem prime23 (p : Nat.Primes) (hp : exceptions Base23 integer23 + 23 < p.val) :
    combined Base23 p.val = twist quadraticFactor sign23 p.val := by
  rw [combined,dite_eq_left p.property]
  change ratio Base23 p * _ = _
  rw [ratio23 p hp,twist]

open Real

theorem mass23_exponential :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∀ P : Finset Nat.Primes, support δ T i P →
          mass Base23 δ T i P ≤ 1/2 + C*exp (-(beta δ*r^2/8*T)) := by
  obtain ⟨r,hr,hr',h⟩ := twist_exponential sign23_character chi23_ne_one sign23_abs
  refine ⟨r,hr,hr',?_⟩
  intro δ hd hδ
  obtain ⟨C,hC,hh⟩ := h quadraticFactor quadraticFactor_abs δ hd hδ
  exact ⟨C/2,by positivity,mass_of_primes Base23 prime23 hδ hh⟩

theorem rows23_exponential :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∀ P : Finset Nat.Primes, support δ T i P →
          ∀ n ≤ length T, meanRow 2 (productAt Base23 integer23 T) δ T i P n ≤
            1/2 + C * exp (-(beta δ*r^2/8*T)) := by
  obtain ⟨r,hr,hr',h⟩ := mass23_exponential
  refine ⟨r,hr,hr',?_⟩
  intro δ hd hδ
  obtain ⟨C,hC,hh⟩ := h δ hd hδ
  obtain ⟨hg,hg'⟩ := rate_comparison hr hr' hd hδ
  have hrows := rows_of_mass Base23 integer23 integer23_pos hd hδ hg hg'.le hh
  rw [show Module.finrank ℚ Base23 = 2 from discriminant23QuadraticSubfield_finrank] at hrows
  exact ⟨inflate C,by unfold inflate; positivity,hrows⟩

/-- Exact requested rate for this field, conditional only on the two indicated
nonvanishing assertions on a finite rectangle. -/
theorem mass23_of_nonvanishing {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hz : ∀ z ∈ rectangle (depth δ) δ (height δ), poleRemoved (1+z) ≠ 0)
    (hl : ∀ z ∈ rectangle (depth δ) δ (height δ),
      DirichletCharacter.LFunction chi23 (1+z) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P → mass Base23 δ T i P ≤ 1/2 + C*tolerance δ T := by
  have he := twist_extends quadraticFactor sign23_character chi23_ne_one hd
    (rational_extends hd hz) hl
  obtain ⟨C,hC,hh⟩ := at_target hd hδ
    (fun n => (twist_bounds quadraticFactor_abs sign23_abs n).1)
    (twist_summable quadraticFactor_abs sign23_abs hd) he
  have hv (T : ℝ) : tolerance δ T = exp (-(rate δ*T)) := by
    unfold tolerance rate
    congr 1
    ring
  simp_rw [hv] at hh ⊢
  exact ⟨C/2,by positivity,mass_of_primes Base23 prime23 hδ hh⟩

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.split_iff_23
#print axioms FieldTarget.LiuAverage.prime23
#print axioms FieldTarget.LiuAverage.mass23_exponential
#print axioms FieldTarget.LiuAverage.rows23_exponential
#print axioms FieldTarget.LiuAverage.mass23_of_nonvanishing
