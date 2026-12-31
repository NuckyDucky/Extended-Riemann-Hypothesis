import LibrarianHelixSign29
import LibrarianHelixResidue29
import DedekindDiscriminant23Hilbert
import DedekindDiscriminant23NormForms
import Discriminant23ContourWindow
import Discriminant23CutoffAudit
import OrbSextic
import TurnMean
import Discriminant23RamifiedPrime
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
/- Adapted from Discriminant23QuadraticResidue, lines 8–70. -/
namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget IsDedekindDomain NumberField
open scoped NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local instance (priority := 5000) modEq (n : ℕ) : DecidableEq (ZMod n) := ZMod.decidableEq n
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩

/-- The integral generator gives residue degree one precisely when its
polynomial has a root in the rational residue field. -/
theorem quadratic_inertiaDegIn_eq_one_iff_residue_root {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) = 1 ↔
      ∃ r : ZMod p, r ^ 2 - r + 6 = 0 := by
  classical
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let P := cutoffRationalPrime hp
  let : P.asIdeal.IsMaximal := P.isMaximal
  have hNorm : P.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  change P.asIdeal.inertiaDegIn (𝓞 F23) = 1 ↔ _
  constructor
  · intro hd
    obtain ⟨Q⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 F23)))
    let q := Q.val
    let : q.IsPrime := Q.property.1
    let : q.LiesOver P.asIdeal := Q.property.2
    have hdeg : q.inertiaDeg (𝓞 ℚ) = 1 :=
      (Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)).symm.trans hd
    have hqNorm : q.absNorm = p := by
      simpa only [hNorm, hdeg, pow_one] using (Ideal.absNorm_pow_inertiaDeg P.asIdeal q).symm
    let R := (𝓞 F23) ⧸ q
    have hcard : Nat.card R = p := by
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hqNorm
    let : Finite R := Nat.finite_of_card_ne_zero (hcard.trans_ne hp.ne_zero)
    let : Fintype R := Fintype.ofFinite R
    let e : ZMod p ≃+* R := ZMod.ringEquivOfPrime R hp (by
      simpa only [Nat.card_eq_fintype_card] using hcard)
    let f := e.symm.toRingHom.comp (Ideal.Quotient.mk q)
    refine ⟨f discriminant23Omega, ?_⟩
    have hpoly : discriminant23Omega ^ 2 - discriminant23Omega + 6 = 0 := by
      linear_combination discriminant23Omega_sq
    calc
      _ = f (discriminant23Omega ^ 2 - discriminant23Omega + 6) := by
        rw [map_add, map_sub, map_pow, map_ofNat]
      _ = f 0 := congrArg (fun x : 𝓞 F23 => f x) hpoly
      _ = 0 := map_zero f
  · rintro ⟨r, hr⟩
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let q := discriminant23ResidueIdeal p r hr
    let hPrime : q.IsPrime := discriminant23ResidueIdeal_isPrime r hr
    let : q.IsPrime := hPrime
    have hqNorm : q.absNorm = p := discriminant23ResidueIdeal_absNorm r hr
    let : q.LiesOver P.asIdeal := ⟨P.isMaximal.eq_of_le (Ideal.comap_ne_top _ hPrime.ne_top) (by
      change Ideal.span {(p : 𝓞 ℚ)} ≤ q.comap (algebraMap (𝓞 ℚ) (𝓞 F23))
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      simpa only [hqNorm] using Ideal.absNorm_mem q)⟩
    have h := Ideal.absNorm_pow_inertiaDeg P.asIdeal q
    rw [hNorm, hqNorm] at h
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal q Gal(F23/ℚ)]
    exact Nat.pow_right_injective hp.one_lt (h.trans (pow_one p).symm)
end
end SuperZetaResearch.Discriminant23SplitMass
/- LibrarianHelixQuadratic29 -/

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.HelixSign29
open SuperZetaResearch.Discriminant23SplitMass
open private split_iff_inertiaDegIn from Discriminant23ContourWindow
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
local notation "F23" => (discriminant23QuadraticSubfield : Type)

/-- The quadratic branch for all good primes, including two. -/
theorem split_iff_nonquiet {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    rationalPrimeSplitsCompletely F23 p ↔ ¬ quiet p := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  exact (split_iff_inertiaDegIn F23 hp (discriminant23_not_dvd_discr hp h23).1).symm.trans
    ((quadratic_inertiaDegIn_eq_one_iff_residue_root hp).trans (residue_iff_nonquiet hp h23))

#print axioms split_iff_nonquiet
end FieldTarget.CylinderThesis.Ellipse.HelixSign29
end
/- LibrarianHelixIdeal29 -/

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.HelixSign29
open NumberField IsDedekindDomain ClassFieldTheory S3Windows TurnPulse.Pair
open scoped NumberField nonZeroDivisors
local notation "F23" => (discriminant23QuadraticSubfield : Type)

theorem first_shell {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    byPaint p = e ↔ ∃ x y : ℤ, x^2 + x*y + 6*y^2 = (p:ℤ) := by
  rw [first_mark hp h]
  have hh : 0 < diff p ↔ 0 < reps A p := by
    rcases prime_decomposition hp h with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;>
      rw [diff,ha,hb] <;> decide
  rw [hh,reps,Int.natCast_pos,Set.ncard_pos (finA _)]
  constructor
  · rintro ⟨⟨x,y⟩,hv⟩
    exact ⟨x,y,hv⟩
  · rintro ⟨x,y,hv⟩
    exact ⟨(x,y),hv⟩

theorem paint_norm {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    byPaint p = e ↔ ∃ z : 𝓞 F23, (Algebra.norm ℤ z).natAbs = p := by
  rw [first_shell hp h]
  constructor
  · rintro ⟨x,y,hxy⟩
    refine ⟨(x : 𝓞 F23) + y * discriminant23Omega,?_⟩
    rw [discriminant23_quadratic_norm,hxy,Int.natAbs_natCast]
  · rintro ⟨z,hz⟩
    obtain ⟨x,y,he⟩ : ∃ x y : ℤ, z = (x : 𝓞 F23) + y * discriminant23Omega :=
      ⟨_,_,discriminant23Integers_coordinates z⟩
    rw [he,discriminant23_quadratic_norm] at hz
    have hn : 0 ≤ x^2+x*y+6*y^2 := by nlinarith [sq_nonneg (2*x+y),sq_nonneg y]
    exact ⟨x,y,by rw [← hz,Int.natCast_natAbs,abs_of_nonneg hn]⟩

theorem class_principal (v : HeightOneSpectrum (𝓞 F23)) :
    ClassGroup.mk F23 (finitePrimeFractionalIdeal v) = 1 ↔ v.asIdeal.IsPrincipal := by
  have hn : v.asIdeal ∈ (Ideal (𝓞 F23))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have eq : finitePrimeFractionalIdeal v = FractionalIdeal.mk0 F23 ⟨v.asIdeal,hn⟩ :=
    Units.ext (by rfl)
  rw [eq,ClassGroup.mk_mk0]
  exact ClassGroup.mk0_eq_one_iff hn

theorem paint_ideal {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    byPaint p = e ↔ ∃ v : HeightOneSpectrum (𝓞 F23), v.asIdeal.absNorm = p ∧
      ClassGroup.mk F23 (finitePrimeFractionalIdeal v) = 1 := by
  rw [paint_norm hp h]
  constructor
  · rintro ⟨z,hz⟩
    let I : Ideal (𝓞 F23) := Ideal.span {z}
    have hn : I.absNorm = p := (Ideal.absNorm_span_singleton z).trans hz
    have hI : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm
      (by rw [hn]; exact (Nat.prime_iff.mp hp).irreducible)
    have hne : I ≠ ⊥ := by
      intro he
      rw [he,Ideal.absNorm_bot] at hn
      exact hp.ne_zero hn.symm
    let v : HeightOneSpectrum (𝓞 F23) := ⟨I,hI,hne⟩
    refine ⟨v,hn,(class_principal v).mpr ?_⟩
    exact ⟨⟨z,rfl⟩⟩
  · rintro ⟨v,hn,hc⟩
    let : v.asIdeal.IsPrincipal := (class_principal v).mp hc
    obtain ⟨z,hz⟩ := Submodule.IsPrincipal.principal v.asIdeal
    refine ⟨z,?_⟩
    rwa [hz,Ideal.absNorm_span_singleton] at hn

#print axioms first_shell
#print axioms paint_norm
#print axioms class_principal
#print axioms paint_ideal
end FieldTarget.CylinderThesis.Ellipse.HelixSign29
end
/- LibrarianHelixSextic29 -/

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.HelixSign29
open NumberField IsDedekindDomain ClassFieldTheory S3Windows
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
open private split_iff_inertiaDegIn from Discriminant23ContourWindow
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

theorem split_at_lower {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23)
    (v : HeightOneSpectrum (𝓞 F23))
    (hv : v.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    rationalPrimeSplitsCompletely L23 p ↔ v.asIdeal.absNorm = p ∧
      ClassGroup.mk F23 (finitePrimeFractionalIdeal v) = 1 := by
  let J := cutoffRationalPrime hp
  let : J.asIdeal.IsMaximal := J.isMaximal
  let : v.asIdeal.IsPrime := v.isPrime
  let : v.asIdeal.LiesOver J.asIdeal := hv
  obtain ⟨R⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L23)))
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨R.val,R.property.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot R.property⟩
  let hP : P.asIdeal.LiesOver v.asIdeal := R.property.2
  let : P.asIdeal.IsPrime := P.isPrime
  let : P.asIdeal.LiesOver J.asIdeal := Ideal.LiesOver.trans _ v.asIdeal _
  have hL : (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) =
      P.asIdeal.inertiaDeg (𝓞 ℚ) :=
    Ideal.inertiaDegIn_eq_inertiaDeg J.asIdeal P.asIdeal Gal(L23/ℚ)
  have hN := Ideal.absNorm_pow_inertiaDeg J.asIdeal v.asIdeal
  have hn : J.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  rw [hn] at hN
  have base : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 ↔ v.asIdeal.absNorm = p := by
    constructor
    · intro h
      simpa only [h,pow_one] using hN.symm
    · intro h
      exact Nat.pow_right_injective hp.one_lt (hN.trans (h.trans (pow_one p).symm))
  have one (a b : ℕ) : a*b = 1 ↔ a = 1 ∧ b = 1 := by
    constructor
    · exact fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩
    · rintro ⟨rfl,rfl⟩; rfl
  rw [← split_iff_inertiaDegIn L23 hp (discriminant23_not_dvd_discr hp h23).2,
    hL,Ideal.inertiaDeg_tower (R := 𝓞 ℚ) v.asIdeal P.asIdeal,
    discriminant23_relative_residue_degree_eq_class_order v P hP,
    one,base,orderOf_eq_one_iff]

theorem sextic_split_iff_paint {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    rationalPrimeSplitsCompletely L23 p ↔ byPaint p = e := by
  rw [paint_ideal hp h23]
  let J := cutoffRationalPrime hp
  constructor
  · intro h
    obtain ⟨Q⟩ := (inferInstance : Nonempty (J.asIdeal.primesOver (𝓞 F23)))
    let v : HeightOneSpectrum (𝓞 F23) :=
      ⟨Q.val,Q.property.1,Ideal.ne_bot_of_mem_primesOver J.ne_bot Q.property⟩
    exact ⟨v,(split_at_lower hp h23 v Q.property.2).mp h⟩
  · rintro ⟨v,hn,hc⟩
    let : v.asIdeal.IsPrime := v.isPrime
    have hv : v.asIdeal.LiesOver J.asIdeal := by
      refine ⟨J.isMaximal.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
      change Ideal.span {(p : 𝓞 ℚ)} ≤ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F23))
      rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_natCast]
      simpa only [hn] using Ideal.absNorm_mem v.asIdeal
    exact (split_at_lower hp h23 v hv).mpr ⟨hn,hc⟩

#print axioms split_at_lower
#print axioms sextic_split_iff_paint
end FieldTarget.CylinderThesis.Ellipse.HelixSign29
end
noncomputable section
namespace PrimeOrb.Descent31
open FieldTarget FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.HelixSign29
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open NumberField
open scoped Classical
open private cubicRootCount_eq_filter from Discriminant23CutoffAudit
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "R" => discriminant23CubicRootCount

theorem counts (p : ℕ) (hp : p.Prime) :
    reps B p - reps A p = 2 * (1 - (R p : ℤ)) := by
  by_cases h : p = 23
  · subst p
    have hR : R 23 = 2 := by
      rw [cubicRootCount_eq_filter hp]
      decide +kernel
    have hh := exceptional_power 1
    rw [pow_one] at hh
    rw [Nat.cast_ofNat,hh.1,hh.2,hR]
    decide
  rw [← raw hp h,split_mark hp h _ _ (split_iff_nonquiet hp h) (sextic_split_iff_paint hp h)]
  have t := discriminant23CubicRootCount_eq_split_indicators hp h
  by_cases hk : rationalPrimeSplitsCompletely L23 p <;>
    by_cases hs : rationalPrimeSplitsCompletely F23 p <;>
      norm_num [hk,hs] at t ⊢ <;> linarith

#print axioms counts

theorem mark_eq (p : ℕ) (hp : p.Prime) :
    1 - (R p : ℝ) = ((reps B p : ℝ) - reps A p) / 2 := by
  have hh := congrArg (Int.cast : ℤ → ℝ) (counts p hp)
  push_cast at hh
  linarith

theorem turn_eq (p : ℕ) (hp : p.Prime) :
    ((1 - (R p : ℝ)) + 2) * (1 - (R p : ℝ))^2 =
      3 * (reps B p : ℝ) / 2 + (if p = 23 then 1 else 0) := by
  rw [mark_eq p hp]
  by_cases h : p = 23
  · subst p
    have hh := exceptional_power 1
    rw [pow_one] at hh
    norm_num [hh.1,hh.2]
  rcases prime_decomposition hp h with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;>
    norm_num [ha,hb,h]

theorem small (p : ℕ) (h : p = 2 ∨ p = 3) :
    reps A p = 0 ∧ reps B p = 2 ∧ R p = 0 := by
  have hp : p.Prime := by rcases h with rfl|rfl <;> decide
  have hr : R p = 0 := by
    rcases h with rfl|rfl <;> rw [cubicRootCount_eq_filter hp] <;> decide +kernel
  have hc := counts p hp
  rw [hr] at hc
  rcases prime_decomposition hp (by omega) with ⟨_,ha,hb⟩|⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;> omega

#print axioms mark_eq
#print axioms turn_eq
#print axioms small
end PrimeOrb.Descent31
end


