import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import OrbSextic
import DedekindGaloisSplitCells
import Discriminant23CubicRootTrace
import Discriminant23RamifiedPrime
import DedekindRationalLogDerivative
import TurnFront

/- The regular primes -/
/-!
The actual rational-prime-power coefficients for Lemma 25.1 away from 23.
The construction of the three prime ideals and the split tests in
unramified_mass follow discriminant23CubicRootCount_eq_split_indicators
in Discriminant23CubicRootTrace.lean. We retain every positive exponent
and work with the residue-degree masses before multiplying by log p.
-/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
attribute [local instance 3000] instDecidableEqFin
open private inertiaDegIn_rat_eq sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private perm_cube_eq_one_iff_sign from S3QuadraticSign
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 2300000
set_option maxRecDepth 7300

theorem fixes_iff (σ : Gal(L23/ℚ)) :
    σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ σ^3 = 1 := by
  rw [← discriminant23_sign_eq_one_iff_fixes_quadratic,discriminant23PermutationSign]
  have h := perm_cube_eq_one_iff_sign (discriminant23GaloisPermutation σ)
  rw [← map_pow, ← map_one discriminant23GaloisPermutation,
    discriminant23GaloisPermutation.injective.eq_iff] at h
  exact (h.trans (by rw [Units.ext_iff]; rfl)).symm

theorem two_or_three (σ : Gal(L23/ℚ)) : σ^3 = 1 ∨ σ^2 = 1 := by
  have all : ∀ g : Equiv.Perm (Fin 3), g^3 = 1 ∨ g^2 = 1 := by decide +kernel
  have h := all (discriminant23GaloisPermutation σ)
  rw [← map_pow,← map_pow,← map_one discriminant23GaloisPermutation,
      discriminant23GaloisPermutation.injective.eq_iff,
      discriminant23GaloisPermutation.injective.eq_iff] at h
  exact h

open scoped Classical

theorem six_power (σ : Gal(L23/ℚ)) (k : ℕ) :
    (if σ^k = 1 then 6 else 0) +
      (if (σ ≠ 1 ∧ σ^3 = 1) ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * (if (σ^k)^3 = 1 then 2 else 0) := by
  by_cases h : σ = 1
  · simp [h]
  by_cases hc : σ^3 = 1
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
    have ho : orderOf σ = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
        (fun e => h (orderOf_eq_one_iff.mp e))
    have cond : σ^k = 1 ↔ 3 ∣ k := by rw [← orderOf_dvd_iff_pow_eq_one,ho]
    have he : (σ^k)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
    by_cases h3 : 3 ∣ k <;> simp [he,cond,h,hc,h3]
  · have h2 := (two_or_three σ).resolve_left hc
    have he : (σ^k)^3 = σ^k := by
      rw [pow_succ,← pow_mul,mul_comm k,pow_mul,h2,one_pow,one_mul]
    by_cases e : σ^k = 1 <;> simp [he,hc,e]

theorem unramified_mass {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (k : ℕ) :
    residueDegreeMass L23 p k + (if Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * residueDegreeMass F23 p k := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let q := cutoffRationalPrime hp
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  let : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 F23) q.asIdeal
  let Q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q₀.val, Q₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q₀.property⟩
  let hQ : Q.asIdeal.LiesOver q.asIdeal := Q₀.property.2
  let : Q.asIdeal.LiesOver q.asIdeal := hQ
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 L23) Q.asIdeal
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver Q.ne_bot P₀.property⟩
  let hP : P.asIdeal.LiesOver Q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  let hOver : P.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have hDisc := discriminant23_not_dvd_discr hp h23
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hTop : σ = 1 ↔ rationalPrimeSplitsCompletely L23 p := by
    rw [sexticSplit_iff_inertiaDegIn hp hDisc.2, ← orderOf_eq_one_iff, hOrder]
    change _ ↔ q.asIdeal.inertiaDegIn (𝓞 L23) = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)]
  have hBot : σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ rationalPrimeSplitsCompletely F23 p := by
    have hFix := discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23) Q P hQ hP σ hσ 1
    simp only [pow_one, Nat.dvd_one] at hFix
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hCount := galois_unramified_prime_count F23 hp hDisc.1
    have hf : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [hFix, ← hf]
    change I.inertiaDegIn (𝓞 F23) = 1 ↔ _
    change (I.primesOver (𝓞 F23)).ncard * I.inertiaDegIn (𝓞 F23) = Module.finrank ℚ F23 at hCount
    constructor
    · intro h
      exact (mul_one _).symm.trans (h ▸ hCount)
    · intro h
      change (I.primesOver (𝓞 F23)).ncard = Module.finrank ℚ F23 at h
      rw [h] at hCount
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hCount.trans (mul_one _).symm)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have top : I.inertiaDegIn (𝓞 L23) ∣ k ↔ σ ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hOrder]
    have f : I.inertiaDegIn (𝓞 L23) = P.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq L23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)
    rw [f]
  have bot : I.inertiaDegIn (𝓞 F23) ∣ k ↔ (σ ^ k)^3 = 1 := by
    have f : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [f, ← fixes_iff]
    exact (discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23)
      Q P hQ hP σ hσ k).symm
  have tag : Sextic.tag23 p = 2 ↔ σ ≠ 1 ∧ σ^3 = 1 := by
    rw [← fixes_iff,hBot,Ne,hTop,Sextic.tag23]
    by_cases h : rationalPrimeSplitsCompletely L23 p
    · simp [h]
    by_cases g : rationalPrimeSplitsCompletely F23 p
    · simp [h,g]
    · simp [h,g]
  rw [residueDegreeMass_of_unramified_galois_prime L23 hp hDisc.2,
      residueDegreeMass_of_unramified_galois_prime F23 hp hDisc.1,
      discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank]
  dsimp only [I] at top bot
  simp only [tag,top,bot]
  exact six_power σ k

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.fixes_iff
#print axioms PrimeOrb.Continuous.two_or_three
#print axioms PrimeOrb.Continuous.six_power
#print axioms PrimeOrb.Continuous.unramified_mass

end

/- The prime 23. From the checked Ramified/Ramified.lean supplied for this proof. -/
/-! Masses over the integer ideal (23). The sextic argument adapts the
checked IdentityField.lean:125–196 from work/lean-night/proofs.
The quadratic calculation works directly over ℤ, avoiding a base change
from the earlier calculation over the integers of ℚ. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget SuperZetaResearch.Discriminant23SplitMass IsDedekindDomain
open NumberField Finset
open scoped NumberField Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "W" => Discriminant23GaloisField
local notation "v23" => discriminant23RamifiedPrime
local notation "I23" => (Ideal.span {((23 : ℕ) : ℤ)})
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem over_23 : (v23).asIdeal.LiesOver I23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  refine ⟨Ideal.IsMaximal.eq_of_le (inferInstance : (I23).IsMaximal)
    (Ideal.comap_ne_top _ (v23).isPrime.ne_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  change algebraMap ℤ (𝓞 F23) (23 : ℤ) ∈ (v23).asIdeal
  simpa only [map_ofNat, discriminant23_ramifiedPrime_absNorm, Nat.cast_ofNat] using
    Ideal.absNorm_mem (v23).asIdeal

private theorem lower_primes_23 : primesOverFinset I23 (𝓞 F23) = {(v23).asIdeal} := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext q
  rw [mem_primesOverFinset_iff hI, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,ho⟩
    let : q.LiesOver I23 := ho
    have h23 : (23 : 𝓞 F23) ∈ q := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver q I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    apply Eq.symm
    apply (v23).isMaximal.eq_of_le hq.ne_top
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    apply hq.mem_of_pow_mem 2
    rw [discriminant23_ramifiedGenerator_sq]
    exact q.neg_mem h23
  · rintro rfl
    exact ⟨(v23).isPrime, over_23⟩

theorem lower_23_mass (k : ℕ) :
    FieldTarget.residueDegreeMass (FieldTarget.discriminant23QuadraticSubfield : Type) 23 k = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (v23).asIdeal.LiesOver I23 := over_23
  let : (v23).asIdeal.IsPrime := (v23).isPrime
  have hf : (v23).asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 23)
    change 23 ^ (v23).asIdeal.inertiaDeg ℤ = (23:ℕ)^1
    rw [Ideal.pow_inertiaDeg 23 (v23).asIdeal, discriminant23_ramifiedPrime_absNorm, pow_one]
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter, lower_primes_23, Finset.sum_singleton]
  simp [hf]

/-- The principal ideal above 23 has relative residue degree one. -/
private theorem relative_23 (P : HeightOneSpectrum (𝓞 W)) (ho : P.asIdeal.LiesOver (v23).asIdeal) :
    P.asIdeal.inertiaDeg (𝓞 F23) = 1 := by
  have h := discriminant23_pairedClassLogWeight_eq v23 P ho 1
  rw [discriminant23PairedClassLogWeight, discriminant23_classWeight_at_ramifiedPrime,
    discriminant23_classWeight_at_ramifiedPrime] at h
  by_contra hn
  norm_num [Nat.dvd_one,hn] at h

/-- Over 23, containing 23 and containing the ramified generator are equivalent. -/
private theorem primes_23 :
    primesOverFinset I23 (𝓞 W) = primesOverFinset (v23).asIdeal (𝓞 W) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext P
  rw [mem_primesOverFinset_iff hI, mem_primesOverFinset_iff (v23).ne_bot]
  constructor
  · rintro ⟨hP, ho⟩
    let : P.LiesOver I23 := ho
    have h23 : (23 : 𝓞 W) ∈ P := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver P I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    refine ⟨hP, ⟨(v23).isMaximal.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_⟩⟩
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    change algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator ∈ P
    apply hP.mem_of_pow_mem 2
    rw [← map_pow, discriminant23_ramifiedGenerator_sq, map_neg, map_ofNat]
    exact P.neg_mem h23
  · rintro ⟨hP, ho⟩
    let : P.LiesOver (v23).asIdeal := ho
    let : (v23).asIdeal.LiesOver I23 := over_23
    exact ⟨hP, Ideal.LiesOver.trans _ (v23).asIdeal _⟩

theorem upper_23_mass (k : ℕ) : residueDegreeMass W 23 k = 3 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  let : (v23).asIdeal.IsMaximal := (v23).isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 W) (v23).asIdeal
  let P : HeightOneSpectrum (𝓞 W) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver (v23).ne_bot P₀.property⟩
  have card := discriminant23_relative_prime_count_mul_residue_degree v23 P P₀.property.2
  rw [relative_23 P P₀.property.2, mul_one] at card
  have hI : I23 ≠ ⊥ := by simp
  have one (Q : Ideal (𝓞 W)) (hQ : Q ∈ primesOverFinset I23 (𝓞 W)) :
      Q.inertiaDeg ℤ = 1 := by
    obtain ⟨hp,ho⟩ := (mem_primesOverFinset_iff hI (𝓞 W)).mp hQ
    let : Q.IsPrime := hp
    let : Q.LiesOver I23 := ho
    rw [primes_23] at hQ
    have hv := (mem_primesOverFinset_iff (v23).ne_bot (𝓞 W)).mp hQ
    let : Q.LiesOver (v23).asIdeal := hv.2
    let Z : HeightOneSpectrum (𝓞 W) := ⟨Q,hp,Ideal.ne_bot_of_mem_primesOver (v23).ne_bot hv⟩
    have hf : Q.inertiaDeg (𝓞 F23) = 1 := relative_23 Z hv.2
    have hn := Ideal.absNorm_pow_inertiaDeg (v23).asIdeal Q
    rw [discriminant23_ramifiedPrime_absNorm,hf] at hn
    exact Nat.pow_right_injective (by decide : 1 < 23) ((Ideal.pow_inertiaDeg 23 Q).trans hn.symm)
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter]
  calc
    _ = ∑ _Q ∈ primesOverFinset I23 (𝓞 W), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      simp only [one Q hQ, one_dvd, ite_true]
    _ = 3 := by rw [primes_23]; simpa using card

#print axioms lower_23_mass
#print axioms upper_23_mass
end PrimeOrb.Continuous
end

/- The coefficient majorant -/
/-!
An upper estimate on closed integer intervals with a fixed nonnegative majorant.
The prefix identity and the induction for partial_sum follow PhaseAbel29.lean
in work/phase-abel29 (lines 10–48). The following transfer uses
left-closed prime windows and permits every exponent 0 < κ ≤ 1.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter Finset OrbArithmetic.Sharp
open scoped Classical Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
def D (d : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.Icc 1 n, d i) - n

lemma D_step (d : ℕ → ℝ) (n : ℕ) :
    d (n+1) = 1 + D d (n+1) - D d n := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
  ring

theorem partial_sum (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      (1+e)*(Real.log b-Real.log a)+1/a+e+D d b/b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Nat.cast_sub ha,Nat.cast_one] at lo
    rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, zero_add]
    field_simp
    linarith
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have inc : D d b / b + d (b+1) / ((b:ℝ)+1) ≤
        (1+e)*(Real.log ((b:ℝ)+1) - Real.log b) + D d (b+1)/((b:ℝ)+1) := by
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1+e)) _)
      rw [D_step d b]
      field_simp
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
    linarith only [inc,ih (fun k hk h => hd k hk (by omega))]


/-- This condition may be imposed after any fixed finite exceptional set. -/
def covers (d : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ n : ℕ, N ≤ n → 0 ≤ d n) ∧
    ∀ p : Nat.Primes, N ≤ p.val → TurnMean.turn p ≤ d p.val / p.val

def prefixRate (d : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < κ → ∀ᶠ k : ℕ in atTop,
    |D d k| ≤ exp (-t*log k) * k

theorem primes_below_closed {d : ℕ → ℝ} {N : ℕ} (hd : covers d N)
    {y c : ℝ} (hc : 0 ≤ c) (hn : N ≤ ⌈exp y⌉₊) :
    cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤
      ∑ n ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊, d n / n := by
  let A := lower (y+c) \ lower y
  have eq : ∑ p ∈ A, TurnMean.turn p = cut TurnMean.turn (y+c) - cut TurnMean.turn y :=
    sum_sdiff_eq_sub fun _ hp => mem_lower.mpr
      ((mem_lower.mp hp).trans_le (le_add_of_nonneg_right hc))
  have sub (p : Nat.Primes) (hp : p ∈ A) :
      p.val ∈ Finset.Icc ⌈exp y⌉₊ ⌊exp (y+c)⌋₊ := by
    unfold A at hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
    rw [Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (exp_pos _).le]
    exact ⟨(le_log_iff_exp_le (ppos p)).mp hp.2, (log_le_iff_le_exp (ppos p)).mp hp.1.le⟩
  rw [← eq]
  calc
    _ ≤ ∑ p ∈ A, d p.val / p.val :=
      sum_le_sum fun p hp => hd.2 p (hn.trans (Finset.mem_Icc.mp (sub p hp)).1)
    _ = ∑ n ∈ A.image (fun p => p.val), d n / n :=
      by
        symm
        apply Finset.sum_image
        intro p _ q _ h
        exact Subtype.ext h
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr sub
      · intro n h _
        exact div_nonneg (hd.1 n (hn.trans (Finset.mem_Icc.mp h).1)) (by positivity)

theorem closed_upper (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {y c E : ℝ} (lo : exp y ≤ a) (hi : (b:ℝ) ≤ exp (y+c))
    (hh : 1/(a:ℝ) ≤ E) (he : 0 ≤ E)
    (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ E*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤ c + (c+3)*E := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have bp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
  have w : log b-log a ≤ c := by
    linarith only [(le_log_iff_exp_le ap).mpr lo,(log_le_iff_le_exp bp).mpr hi]
  have e : D d b/b ≤ E := (div_le_iff₀ bp).mpr (abs_le.mp (hd b (by omega) le_rfl)).2
  apply (partial_sum d ha hab he hd).trans
  linarith only [e, hh, mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 1+E)]

theorem below_ceil {y : ℝ} (hy : 1 ≤ y) :
    exp (y-1) ≤ ((⌈exp y⌉₊-1:ℕ):ℝ) := by
  have hp : 1 ≤ ⌈exp y⌉₊ := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have h : 1 ≤ exp (y-1) := one_le_exp_iff.mpr (sub_nonneg.mpr hy)
  have e : 2 * exp (y-1) ≤ exp y := by
    calc
      _ ≤ exp 1 * exp (y-1) := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  rw [Nat.cast_sub hp,Nat.cast_one]
  linarith only [e,h,Nat.le_ceil (exp y)]

/-- A signed summatory bound with its exact integer endpoint k = ceil(exp y)-1
is sufficient for every positive fixed width c. -/
theorem upper_of_prefix {d : ℕ → ℝ} {N : ℕ} {κ c t : ℝ} (hc : 0 < c)
    (hd : covers d N) (hk : κ ≤ 1) (rate : prefixRate d κ) (ht : 0 < t) (tk : t < κ) :
    ∀ᶠ y : ℝ in atTop,
      cut TurnMean.turn (y+c) - cut TurnMean.turn y ≤ c + exp (-t*y) := by
  obtain ⟨r,tr,rk⟩ := exists_between tk
  have rp := ht.trans tr
  obtain ⟨K,hK⟩ := eventually_atTop.mp (rate r rp rk)
  have lim : Tendsto (fun y : ℝ => exp (y-1)) atTop atTop :=
    by
      apply tendsto_exp_atTop.comp
      apply tendsto_atTop.2
      intro z
      filter_upwards [eventually_ge_atTop (z+1)] with y hy
      linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    lim.eventually (eventually_ge_atTop ((max K N:ℕ):ℝ)),
    (tendsto_id.const_mul_atTop (sub_pos.mpr tr)).eventually
       (eventually_ge_atTop (log (c+3)+r))] with y hy hl hcost
  let a := ⌈exp y⌉₊
  let b := ⌊exp (y+c)⌋₊
  have ha : 1 ≤ a := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have hn : max K N ≤ a-1 := Nat.cast_le.mp (hl.trans (below_ceil hy))
  refine (primes_below_closed hd hc.le ((le_max_right K N).trans (hn.trans
    (Nat.sub_le _ _)))).trans ?_
  by_cases hab : a ≤ b
  · let E := exp (-r*(y-1))
    have hE : 1/(a:ℝ) ≤ E := by
      rw [one_div]
      calc
        _ ≤ (exp y)⁻¹ := inv_anti₀ (exp_pos _) (Nat.le_ceil _)
        _ ≤ E := by
          rw [← exp_neg]
          apply exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_right (rk.le.trans hk) (sub_nonneg.mpr hy)]
    have hh (k : ℕ) (ka : a-1 ≤ k) (_ : k ≤ b) : |D d k| ≤ E*k := by
      have ey := (below_ceil hy).trans (Nat.cast_le.mpr ka)
      have kp := (exp_pos _).trans_le ey
      exact (hK k (((le_max_left K N).trans hn).trans ka)).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          ((le_log_iff_exp_le kp).mpr ey) (neg_nonpos.mpr rp.le))) (Nat.cast_nonneg _))
    refine (closed_upper d ha hab (Nat.le_ceil _) (Nat.floor_le (exp_pos _).le)
      hE (exp_pos _).le hh).trans (add_le_add_right ?_ _)
    rw [← log_le_log_iff (mul_pos (by positivity) (exp_pos _)) (exp_pos _),
      log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp]
    change log (c+3) + r ≤ (r-t)*y at hcost
    linarith only [hcost]
  · rw [Finset.Icc_eq_empty hab,Finset.sum_empty]
    positivity

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The nonnegative *prescribed* coefficients of Lemma 25.1. The identification
of their series with the logarithmic derivative is a separate assertion. -/
def presents (n : ℕ) (u : ℕ × ℕ) :=
  Nat.Prime u.1 ∧ 0 < u.2 ∧ n = u.1 ^ u.2

def localValue (p j : ℕ) : ℝ :=
  if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ j then 3 * log p else 0

def coeff (n : ℕ) : ℝ :=
  if h : ∃ u, presents n u then localValue h.choose.1 h.choose.2 else 0

theorem coeff_power {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    coeff (p^j) = localValue p j := by
  have h : ∃ u, presents (p^j) u := ⟨(p,j),hp,hj,rfl⟩
  rw [coeff,dite_eq_left h]
  obtain ⟨hr,hs,he⟩ := h.choose_spec
  obtain ⟨e,f⟩ := hp.pow_inj' hr hj.ne' hs.ne' he
  rw [← e,← f]

theorem coeff_off {n : ℕ} (h : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j) :
    coeff n = 0 := by
  refine dite_eq_right ?_
  exact fun ⟨u,hu⟩ => h ⟨u.1,u.2,hu⟩

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  · rename_i h
    have hp := log_pos (show 1 < (h.choose.1:ℝ) by exact_mod_cast h.choose_spec.1.one_lt)
    unfold localValue
    split <;> positivity
  · exact le_rfl

theorem prime_identity (p : Nat.Primes) (hne : p.val ≠ 23) :
    TurnMean.turn p = (1-1/(p.val:ℝ)) * (coeff p.val / p.val) := by
  have ep : coeff p.val = localValue p.val 1 := by
    simpa only [pow_one] using coeff_power p.property (by decide : 0 < 1)
  have hp := ppos p
  rw [ep,TurnMean.turn,Sextic.average p hne,ClassRows.turn,dLog,localValue]
  by_cases tag : Sextic.tag23 p.val = 2
  · rw [ite_eq_left tag, ite_eq_left ⟨hne,tag,by decide⟩]
    field_simp
    ring
  · rw [ite_eq_right tag, ite_eq_right (fun h => tag h.2.1)]
    ring

theorem coeff_covers : covers coeff 24 := by
  refine ⟨fun n _ => coeff_nonneg n, ?_⟩
  intro p h
  rw [prime_identity p (by omega)]
  exact mul_le_of_le_one_left (div_nonneg (coeff_nonneg p.val) (ppos p).le)
    (sub_le_self _ (by positivity))

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.D_step
#print axioms PrimeOrb.Continuous.partial_sum
#print axioms PrimeOrb.Continuous.primes_below_closed
#print axioms PrimeOrb.Continuous.closed_upper
#print axioms PrimeOrb.Continuous.below_ceil
#print axioms PrimeOrb.Continuous.upper_of_prefix
#print axioms PrimeOrb.Continuous.coeff_power
#print axioms PrimeOrb.Continuous.coeff_off
#print axioms PrimeOrb.Continuous.coeff_nonneg
#print axioms PrimeOrb.Continuous.prime_identity
#print axioms PrimeOrb.Continuous.coeff_covers

end

/- Combined series -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget NumberField
open scoped Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

/-- All rational primes, including 23. The exponents start at one. -/
theorem power_mass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueDegreeMass L23 p k + (if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0)
      = 3 * residueDegreeMass F23 p k := by
  by_cases h : p = 23
  · subst p
    simp [lower_23_mass,upper_23_mass]
  · have he := unramified_mass hp h k
    by_cases ht : Sextic.tag23 p = 2 ∧ ¬3 ∣ k
    · rw [if_pos ⟨h,ht⟩]
      rw [if_pos ht] at he
      exact he
    · rw [if_neg (fun e => ht e.2)]
      rw [if_neg ht] at he
      exact he

/-- The prescribed coefficients are the actual combined Mangoldt coefficients. -/
theorem coefficient_identity (n : ℕ) :
    coeff n = (3/2:ℝ)*numberFieldMangoldt F23 n - (1/2:ℝ)*numberFieldMangoldt L23 n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [coeff_power hp hk,numberFieldMangoldt_primePower _ hp hk,
        numberFieldMangoldt_primePower _ hp hk,localValue]
    have e := power_mass hp k
    split_ifs at e ⊢ with hg
    · have eq : (residueDegreeMass L23 p k:ℝ)+6 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
    · have eq : (residueDegreeMass L23 p k:ℝ)+0 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
  · have no : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j := by
      rintro ⟨p,j,hp,hj,e⟩
      exact h ((isPrimePow_nat_iff n).mpr ⟨p,j,hp,hj,e.symm⟩)
    rw [coeff_off no,numberFieldMangoldt_off_primePowers _ h,
        numberFieldMangoldt_off_primePowers _ h]
    ring

def row : ArithmeticFunction ℂ where
  toFun n := coeff n
  map_zero' := by
    rw [coeff_off (n := 0) (by
      rintro ⟨p,k,hp,_,hpk⟩
      exact (pow_ne_zero k hp.ne_zero) hpk.symm)]
    simp

@[simp] theorem row_eval (n : ℕ) : row n = (coeff n : ℂ) := rfl

/-- The series in §25, normalized as (1/2)ζ'_K/ζ_K − (3/2)ζ'_F/ζ_F. -/
theorem orderrow {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum row s
      ((1/2:ℂ) * logDeriv (dedekindZeta L23) s -
       (3/2:ℂ) * logDeriv (dedekindZeta F23) s) := by
  have h := ((numberFieldMangoldt_hasSum F23 hs).smul (3/2:ℂ)).sub
    ((numberFieldMangoldt_hasSum L23 hs).smul (1/2:ℂ))
  have e : (fun n : ℕ => row n) =
      (3/2:ℂ) • (fun n => (numberFieldMangoldt F23 n:ℂ)) -
      (1/2:ℂ) • (fun n => (numberFieldMangoldt L23 n:ℂ)) := by
    funext n
    rw [row_eval,coefficient_identity]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  rw [← e] at h
  convert h using 1
  ring

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.power_mass
#print axioms PrimeOrb.Continuous.coefficient_identity
#print axioms PrimeOrb.Continuous.row_eval
#print axioms PrimeOrb.Continuous.orderrow
