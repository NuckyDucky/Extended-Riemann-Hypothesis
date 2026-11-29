import DedekindDiscriminant23EulerProduct
import DedekindDiscriminant23Integers

namespace FieldTarget

open NumberField ClassFieldTheory IsDedekindDomain
open DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField BigOperators nonZeroDivisors

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Weight of the two nontrivial class characters at exponent `m`,
after removing the common factor `1 / m` of the Euler logarithms. -/
def discriminant23PairedClassLogWeight (q : Ideal (𝓞 F23)) (m : ℕ) : ℂ :=
  discriminant23ClassWeight 1 q ^ m + discriminant23ClassWeight 2 q ^ m

/-- Every local coefficient of the two class logarithms is determined by
the actual residue degree of the cyclic cubic extension. -/
theorem discriminant23_pairedClassLogWeight_eq
    (q : HeightOneSpectrum (𝓞 F23)) (P : HeightOneSpectrum (𝓞 L23))
    (hP : P.asIdeal.LiesOver q.asIdeal) (m : ℕ) :
    discriminant23PairedClassLogWeight q.asIdeal m =
      (if P.asIdeal.inertiaDeg (𝓞 F23) ∣ m then (3 : ℂ) else 0) - 1 := by
  classical
  let g := ClassGroup.mk F23 (finitePrimeFractionalIdeal q)
  have hWeight (k : ℕ) : discriminant23ClassWeight k q.asIdeal =
      discriminant23ClassCharacter g ^ k := by
    rw [discriminant23ClassWeight, dite_eq_left q.ne_bot, ← ClassGroup.mk_mk0 F23]
    rfl
  have hDegree := discriminant23_relative_residue_degree_eq_class_order q P hP
  rw [discriminant23PairedClassLogWeight, hWeight, hWeight, hDegree, pow_one,
    ← pow_mul, Nat.mul_comm 2 m, pow_mul]
  let z := discriminant23ClassCharacter g ^ m
  change z + z ^ 2 = (if orderOf g ∣ m then (3 : ℂ) else 0) - 1
  by_cases hm : orderOf g ∣ m
  · have hz : z = 1 := by
      dsimp [z]
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hm, map_one]
    norm_num [hm, hz]
  · have hz : z ≠ 1 := by
      intro h
      apply hm
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply discriminant23ClassCharacter_injective
      rw [map_pow, map_one]
      exact h
    have hCube : z ^ 3 = 1 := by
      dsimp [z]
      rw [← pow_mul, Nat.mul_comm, pow_mul, discriminant23ClassCharacter_cube, one_pow]
    have hprod : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      linear_combination hCube
    have hsum := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz)
    rw [ite_eq_right hm]
    linear_combination hsum

/-- The averaged pair of logarithmic coefficients at a rational prime.
If a base prime has residue degree `d`, its exponent is `n / d`, and
factoring out `1 / n` multiplies its contribution by `d`. -/
def discriminant23RationalEulerLogCoeff (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) : ℂ :=
  (∑ q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F23),
    if q.inertiaDeg (𝓞 ℚ) ∣ n then (q.inertiaDeg (𝓞 ℚ) : ℂ) *
      discriminant23PairedClassLogWeight q (n / q.inertiaDeg (𝓞 ℚ)) else 0) / 2

/-- Regrouping both class logarithms at a rational prime gives the two
residue-degree indicators of the standard Galois trace. -/
theorem discriminant23_rationalEulerLogCoeff_eq
    (p : HeightOneSpectrum (𝓞 ℚ)) (q : HeightOneSpectrum (𝓞 F23))
    (P : HeightOneSpectrum (𝓞 L23))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (hu : Algebra.IsUnramifiedAt (𝓞 ℚ) q.asIdeal) (n : ℕ) :
    discriminant23RationalEulerLogCoeff p n =
      (if P.asIdeal.inertiaDeg (𝓞 ℚ) ∣ n then (3 : ℂ) else 0) -
        (if q.asIdeal.inertiaDeg (𝓞 ℚ) ∣ n then 1 else 0) := by
  classical
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let : Finite Gal(F23/ℚ) := IsGaloisGroup.finite Gal(F23/ℚ) ℚ F23
  let : Finite Gal(L23/ℚ) := IsGaloisGroup.finite Gal(L23/ℚ) ℚ L23
  let : IsGaloisGroup Gal(F23/ℚ) (𝓞 ℚ) (𝓞 F23) :=
    IsGaloisGroup.of_isFractionRing Gal(F23/ℚ) (𝓞 ℚ) (𝓞 F23) ℚ F23
  let : IsGaloisGroup Gal(L23/ℚ) (𝓞 ℚ) (𝓞 L23) :=
    IsGaloisGroup.of_isFractionRing Gal(L23/ℚ) (𝓞 ℚ) (𝓞 L23) ℚ L23
  let : q.asIdeal.LiesOver p.asIdeal := hq
  let : P.asIdeal.LiesOver q.asIdeal := hP
  let : P.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans _ q.asIdeal _
  let d := q.asIdeal.inertiaDeg (𝓞 ℚ)
  let D := P.asIdeal.inertiaDeg (𝓞 ℚ)
  let S := IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F23)
  have hCard : S.card * d = 2 := by
    let : Algebra.IsUnramifiedAt (𝓞 ℚ) q.asIdeal := hu
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      p.asIdeal (𝓞 F23) Gal(F23/ℚ)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q.asIdeal Gal(F23/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.asIdeal Gal(F23/ℚ),
      Ideal.ramificationIdx_eq_one q.asIdeal (𝓞 ℚ), one_mul,
      IsGalois.card_aut_eq_finrank, discriminant23QuadraticSubfield_finrank] at h
    rwa [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset p.ne_bot]
  let c : ℂ := (if D ∣ n then 3 else 0) - (if d ∣ n then 1 else 0)
  change (∑ v ∈ S, if v.inertiaDeg (𝓞 ℚ) ∣ n then (v.inertiaDeg (𝓞 ℚ) : ℂ) *
    discriminant23PairedClassLogWeight v (n / v.inertiaDeg (𝓞 ℚ)) else 0) / 2 = c
  calc
    _ = (∑ _ ∈ S, (d : ℂ) * c) / 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      have hvOver := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 F23)).mp hv
      let : v.IsPrime := hvOver.1
      let : v.LiesOver p.asIdeal := hvOver.2
      let v' : HeightOneSpectrum (𝓞 F23) :=
        ⟨v, hvOver.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot hvOver⟩
      obtain ⟨W⟩ := (inferInstance : Nonempty (v.primesOver (𝓞 L23)))
      let W' : HeightOneSpectrum (𝓞 L23) :=
        ⟨W.val, W.property.1, Ideal.ne_bot_of_mem_primesOver v'.ne_bot W.property⟩
      let : W.val.IsPrime := W.property.1
      let : W.val.LiesOver v := W.property.2
      let : W.val.LiesOver p.asIdeal := Ideal.LiesOver.trans _ v _
      have hd : v.inertiaDeg (𝓞 ℚ) = d :=
        Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal v q.asIdeal Gal(F23/ℚ)
      have hD : D = d * W.val.inertiaDeg (𝓞 F23) := calc
        D = W.val.inertiaDeg (𝓞 ℚ) :=
          Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P.asIdeal W.val Gal(L23/ℚ)
        _ = d * W.val.inertiaDeg (𝓞 F23) := by
          rw [Ideal.inertiaDeg_tower (R := 𝓞 ℚ) v W.val, hd]
      rw [hd]
      by_cases hdn : d ∣ n
      · rw [ite_eq_left hdn, discriminant23_pairedClassLogWeight_eq v' W' W.property.2]
        have hDiv : W.val.inertiaDeg (𝓞 F23) ∣ n / d ↔ D ∣ n := by
          rw [hD, Nat.dvd_div_iff_mul_dvd hdn, Nat.mul_comm d]
        change (d : ℂ) * ((if W.val.inertiaDeg (𝓞 F23) ∣ n / d then 3 else 0) - 1) =
          (d : ℂ) * c
        simp only [c, hDiv, ite_eq_left hdn]
      · have hnD : ¬ D ∣ n :=
          fun h ↦ hdn ((show d ∣ D by rw [hD]; exact dvd_mul_right _ _).trans h)
        simp [c, hdn, hnD]
    _ = c := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, hCard]
      ring

#print axioms discriminant23_pairedClassLogWeight_eq
#print axioms discriminant23_rationalEulerLogCoeff_eq

end
end FieldTarget
