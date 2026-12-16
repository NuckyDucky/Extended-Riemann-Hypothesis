import LiuPrime
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
The polynomial test for the cylinder directly from Kummer–Dedekind.
For a good prime it suffices to find one linear factor. Galois conjugacy
gives the same inertia degree at every place over that prime.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open NumberField Polynomial Finset IsDedekindDomain LiuPrime
open scoped NumberField Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

local instance : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)

local instance : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K

theorem split_iff_inertia (p : Nat.Primes) (hd : ¬ (p.val : ℤ) ∣ discr K) :
    Split K p ↔ (Ideal.span ({(p.val : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) = 1 := by
  let I := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  let : Fact p.val.Prime := ⟨p.property⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  have hI : I ≠ ⊥ := by simp [I,p.property.ne_zero]
  constructor
  · intro hs
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) I
    let : Q.val.IsPrime := Q.property.1
    let : Q.val.LiesOver I := Q.property.2
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨Q.val,Q.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val⟩
    have hv : Ideal.absNorm (v.asIdeal.under ℤ) = p.val := by
      change Ideal.absNorm (Q.val.under ℤ) = p.val
      rw [← (Ideal.liesOver_iff Q.val I).mp Q.property.2]
      simp [I]
    exact (Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(K/ℚ)).trans
      (Nat.eq_one_of_mul_eq_one_left (hs v hv))
  · intro hf v hv
    let : v.asIdeal.LiesOver I := by
      refine ⟨?_⟩
      unfold I
      rw [← hv]
      simp
    let : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K)
        (Nat.prime_iff_prime_int.mp p.property)).mp hd v.asIdeal v.isMaximal inferInstance
    rw [Ideal.ramificationIdx_eq_one v.asIdeal ℤ, one_mul,
      ← Ideal.inertiaDegIn_eq_inertiaDeg I v.asIdeal Gal(K/ℚ)]
    exact hf

theorem inertia_iff_root (a : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (he : ¬ p ∣ RingOfIntegers.exponent a) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) = 1 ↔
      ∃ t : ZMod p, ((minpoly ℤ a).map (Int.castRingHom (ZMod p))).IsRoot t := by
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let f := (minpoly ℤ a).map (Int.castRingHom (ZMod p))
  have hf : f ≠ 0 := ((minpoly.monic a.isIntegral).map _).ne_zero
  let e : I.primesOver (𝓞 K) ≃ ↥(RingOfIntegers.monicFactorsMod a p) :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod he
  have hdeg (Q : I.primesOver (𝓞 K)) : I.inertiaDegIn (𝓞 K) = (e Q).val.natDegree := by
    let : Q.val.IsPrime := Q.property.1
    let : Q.val.LiesOver I := Q.property.2
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      he (e Q).property
    change (e.symm (e Q)).val.inertiaDeg ℤ = _ at h
    rw [Equiv.symm_apply_apply] at h
    exact (Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(K/ℚ)).trans h
  constructor
  · intro h
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) I
    obtain ⟨_,hm,hdiv⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp
      (Multiset.mem_toFinset.mp (e Q).property)
    refine ⟨-(e Q).val.coeff 0, dvd_iff_isRoot.mp ?_⟩
    rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C ((hdeg Q).symm.trans h)]
    exact hdiv
  · rintro ⟨t, ht⟩
    let g : ↥(RingOfIntegers.monicFactorsMod a p) :=
      ⟨X - C t, Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hf).mpr
        ⟨irreducible_X_sub_C t, monic_X_sub_C t, dvd_iff_isRoot.mpr ht⟩)⟩
    have h := hdeg (e.symm g)
    rw [Equiv.apply_symm_apply] at h
    exact h.trans (natDegree_X_sub_C t)

/-- The same product as in the cylinder's consecutive polynomial values. -/
def valueProduct (f : ℤ[X]) (m : ℕ) : ℕ :=
  ∏ j ∈ range m, (f.eval (j : ℤ)).natAbs

theorem dvd_valueProduct_iff (f : ℤ[X]) {p m : ℕ} [Fact p.Prime] (hpm : p ≤ m) :
    p ∣ valueProduct f m ↔ ∃ t : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot t := by
  have hp : p.Prime := Fact.out
  let z := Int.castRingHom (ZMod p)
  have heval (j : ℕ) : p ∣ (f.eval (j : ℤ)).natAbs ↔ (f.map z).IsRoot (j : ZMod p) := by
    have hd : p ∣ (f.eval (j : ℤ)).natAbs ↔ (p : ℤ) ∣ f.eval (j : ℤ) := by
      simpa only [Int.natAbs_natCast] using
        (Int.natAbs_dvd_natAbs : (p : ℤ).natAbs ∣ _ ↔ (p : ℤ) ∣ f.eval (j : ℤ))
    rw [hd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change z (f.eval (j : ℤ)) = 0 ↔ (f.map z).eval (j : ZMod p) = 0
    rw [← map_natCast z j, eval_map_apply]
  rw [valueProduct,hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j,_,hj⟩
    exact ⟨j,(heval j).mp hj⟩
  · rintro ⟨t,ht⟩
    exact ⟨t.val,mem_range.mpr (t.val_lt.trans_le hpm),
      (heval t.val).mpr (by rwa [ZMod.natCast_zmod_val])⟩

def exceptions (a : 𝓞 K) : ℕ := RingOfIntegers.exponent a + (discr K).natAbs

theorem split_iff_root (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    (p : Nat.Primes) (hp : exceptions K a < p.val) [Fact p.val.Prime] :
    Split K p ↔ ∃ t : ZMod p.val,
      ((minpoly ℤ a).map (Int.castRingHom (ZMod p.val))).IsRoot t := by
  unfold exceptions at hp
  have he : ¬ p.val ∣ RingOfIntegers.exponent a := fun hd => by
    have := Nat.le_of_dvd ha hd
    omega
  have hd : ¬ (p.val : ℤ) ∣ discr K := fun hd => by
    have hnat : p.val ∣ (discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hnat
    omega
  exact (split_iff_inertia K p hd).trans (inertia_iff_root K a he)

theorem split_iff_dvd (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a) (p : Nat.Primes)
    (hp : exceptions K a < p.val) {m : ℕ} (hm : p.val ≤ m) :
    Split K p ↔ p.val ∣ valueProduct (minpoly ℤ a) m := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact (split_iff_root K a ha p hp).trans (dvd_valueProduct_iff _ hm).symm

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.inertia_iff_root
#print axioms FieldTarget.LiuAverage.split_iff_inertia
#print axioms FieldTarget.LiuAverage.split_iff_dvd
