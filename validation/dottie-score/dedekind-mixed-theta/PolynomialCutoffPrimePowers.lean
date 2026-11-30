import PolynomialQuotientCount
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! A simple root contributes a full copy of the prime-power modulus to
the quotient by a powered falling factorial. Other factors contribute one. -/

namespace FieldTarget

open Finset Polynomial
open scoped Classical

noncomputable section

private def reduction {p e : ℕ} (he : 0 < e) : ZMod (p ^ e) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ he.ne') _

private theorem reduce_divisible {p e : ℕ} [NeZero (p ^ e)] (he : 0 < e)
    {a : ZMod (p ^ e)} (ha : reduction he a = (0 : ZMod p)) : (p : ZMod (p ^ e)) ∣ a := by
  have hz : (a.val : ZMod p) = 0 := by
    have hh := congrArg (reduction (p := p) he) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at hh
    exact hh.trans ha
  obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨j, by rw [← ZMod.natCast_zmod_val a, hj, Nat.cast_mul]⟩

private theorem lift_isUnit {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hSurj : Function.Surjective φ)
    (hNil : ∀ x, φ x = 0 → IsNilpotent x) {x : R} (hx : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := hSurj (↑u⁻¹ : S)
  have h := hNil (x * y - 1) (by simp [hu.symm, hy])
  exact isUnit_of_mul_isUnit_left (by simpa using h.isUnit_one_add : IsUnit (x * y))

private theorem reduction_isUnit {p e : ℕ} [NeZero (p ^ e)] (he : 0 < e)
    {a : ZMod (p ^ e)} (ha : IsUnit ((reduction he) a)) : IsUnit a := by
  apply lift_isUnit (reduction he) (ZMod.castHom_surjective _) _ ha
  intro y hy
  obtain ⟨z, rfl⟩ := reduce_divisible he hy
  exact ⟨e, by rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩

private theorem lift_coprime {p e : ℕ} [NeZero (p ^ e)] (he : 0 < e)
    {f g : (ZMod (p ^ e))[X]} (h : IsCoprime (f.map (reduction he)) (g.map (reduction he))) :
    IsCoprime f g := by
  let φ := Polynomial.mapRingHom (reduction (p := p) he)
  have hs := Polynomial.map_surjective (reduction (p := p) he) (ZMod.castHom_surjective _)
  obtain ⟨a₀, b₀, hab⟩ := h
  obtain ⟨a, ha⟩ := hs a₀
  obtain ⟨b, hb⟩ := hs b₀
  have hNil (w : (ZMod (p ^ e))[X]) (hw : φ w = 0) : IsNilpotent w := by
    have hd : C (p : ZMod (p ^ e)) ∣ w := (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ by
      apply reduce_divisible he
      have hcoeff := congrArg (fun q : (ZMod p)[X] ↦ q.coeff i) hw
      change (w.map (reduction he)).coeff i = (0 : (ZMod p)[X]).coeff i at hcoeff
      simpa only [coeff_map, coeff_zero] using hcoeff
    obtain ⟨q, rfl⟩ := hd
    exact ⟨e, by rw [mul_pow, ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero, zero_mul]⟩
  have hUnit := lift_isUnit φ hs hNil (x := a * f + b * g) (by
    change IsUnit (φ (a * f + b * g))
    rw [map_add, map_mul, map_mul]
    change IsUnit (a.map (reduction he) * f.map (reduction he) +
      b.map (reduction he) * g.map (reduction he))
    rw [ha, hb, hab]
    exact isUnit_one)
  obtain ⟨u, hu⟩ := hUnit
  refine ⟨↑u⁻¹ * a, ↑u⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ← hu]
  exact Units.inv_mul u

private theorem reduce_padic {p e : ℕ} [Fact p.Prime] (he : 0 < e) (a : ℤ_[p]) :
    (reduction (p := p) he) (PadicInt.toZModPow e a) = PadicInt.toZMod a := by
  have hd : (p : ℤ_[p]) ^ e ∣ a - (PadicInt.appr a e : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec e a)
  have hD : (p : ℤ_[p]) ∣ a - (PadicInt.appr a e : ℤ_[p]) := (dvd_pow_self _ he.ne').trans hd
  have hZero : PadicInt.toZMod (a - (PadicInt.appr a e : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact hD
  rw [map_sub, sub_eq_zero, map_natCast] at hZero
  change (reduction (p := p) he) ((PadicInt.appr a e : ℕ) : ZMod (p ^ e)) = _
  rw [map_natCast, ← hZero]

private theorem lift_simple_root {p e : ℕ} [Fact p.Prime] (he : 0 < e)
    {f : ℤ[X]} {x : ZMod p} (hx : (f.map (Int.castRingHom (ZMod p))).IsRoot x)
    (hfx : ((f.map (Int.castRingHom (ZMod p))).derivative.eval x) ≠ 0) :
    ∃ y : ZMod (p ^ e), (f.map (Int.castRingHom _)).IsRoot y ∧ reduction he y = x := by
  let a : ℤ_[p] := x.val
  have ha : PadicInt.toZMod a = x := by simp [a]
  have hEval (g : ℤ[X]) (v : ℤ_[p]) (A : Type) [CommRing A] (φ : ℤ_[p] →+* A) :
      φ (g.aeval v) = (g.map (Int.castRingHom A)).eval (φ v) := by
    rw [aeval_def, eval_map, hom_eval₂,
      show φ.comp (algebraMap ℤ ℤ_[p]) = Int.castRingHom A from RingHom.ext_int _ _]
  have hF : PadicInt.toZMod (f.aeval a) = 0 := by rw [hEval, ha]; exact hx
  have hD : PadicInt.toZMod (f.derivative.aeval a) ≠ 0 := by
    rw [hEval, ha, ← derivative_map]
    exact hfx
  have hNorm : ‖f.aeval a‖ < 1 := by
    apply PadicInt.not_isUnit_iff.mp
    intro hu
    have h := hu.map PadicInt.toZMod
    rw [hF] at h
    exact not_isUnit_zero h
  have hUnit : IsUnit (f.derivative.aeval a) := by
    by_contra hn
    apply hD
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact hn
  obtain ⟨v, hv, hvNorm, _, _⟩ := hensels_lemma (F := f) (a := a) (by
    rw [PadicInt.isUnit_iff.mp hUnit, one_pow]
    exact hNorm)
  let φ := PadicInt.toZModPow e (p := p)
  refine ⟨φ v, ?_, ?_⟩
  · exact (hEval f v _ φ).symm.trans (by simp [hv])
  · rw [reduce_padic, ← ha, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod]
    rw [PadicInt.isUnit_iff.mp hUnit] at hvNorm
    exact PadicInt.not_isUnit_iff.mpr hvNorm

private theorem eval_derivative_ne_zero_of_separable {F : Type*} [Field F] {f : F[X]}
    (hf : f.Separable) {x : F} (hx : f.IsRoot x) : f.derivative.eval x ≠ 0 := by
  obtain ⟨a, b, h⟩ := hf
  intro hD
  have hx' : f.eval x = 0 := hx
  have h' := congrArg (fun q : F[X] ↦ q.eval x) h
  simp only [eval_add, eval_mul, hx', hD, mul_zero, add_zero, eval_one, zero_ne_one] at h'

/-- The falling factorial used for the integral polynomial comparison. -/
def cutoffFallingPolynomial (m : ℕ) : ℤ[X] := ∏ j ∈ range m, (X - C (j : ℤ))

private theorem falling_map {R : Type*} [CommRing R] (m : ℕ) :
    (cutoffFallingPolynomial m).map (Int.castRingHom R) = ∏ j ∈ range m, (X - C (j : R)) := by
  simp [cutoffFallingPolynomial, Polynomial.map_prod]

/-- At prime-power modulus `p^e`, each distinct root of the squarefree
reduction gives a factor of `p^e` in the quotient. The outer power of the
falling factorial brings every lifted root to the full required depth. -/
theorem card_poly_cutoff_quotient_prime_power {p e b m : ℕ} [Fact p.Prime]
    (he : 0 < e) (hb : e ≤ b) (hm : p ≤ m) {f : ℤ[X]} (hf : f.Monic)
    (hSep : (f.map (Int.castRingHom (ZMod p))).Separable) :
    let Q := ZMod (p ^ e)
    Nat.card (Q[X] ⧸ Ideal.span ({f.map (Int.castRingHom Q),
      ((cutoffFallingPolynomial m).map (Int.castRingHom Q)) ^ b} : Set Q[X])) =
      (p ^ e) ^ (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  classical
  let Q := ZMod (p ^ e)
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow he.ne' (Fact.out : p.Prime).one_lt⟩
  let z := Int.castRingHom Q
  let ψ := reduction (p := p) he
  let f₀ := f.map (Int.castRingHom (ZMod p))
  let roots := f₀.roots.toFinset
  let F := f.map z
  let G := (cutoffFallingPolynomial m).map z
  have hF : F.map ψ = f₀ := by
    rw [Polynomial.map_map, show ψ.comp z = Int.castRingHom (ZMod p) from RingHom.ext_int _ _]
  have hRoots (x : ↥roots) : f₀.IsRoot x :=
    (mem_roots ((hf.map _).ne_zero)).mp (Multiset.mem_toFinset.mp x.property)
  choose r hR hRed using fun x : ↥roots ↦ lift_simple_root he (hRoots x)
    (eval_derivative_ne_zero_of_separable hSep (hRoots x))
  let P := ∏ x : ↥roots, (X - C (r x))
  have hMonic : P.Monic := monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C (r x)
  have hCoprime : Pairwise (fun x y : ↥roots ↦ IsCoprime (X - C (r x)) (X - C (r y))) := by
    intro x y hxy
    apply isCoprime_X_sub_C_of_isUnit_sub
    apply reduction_isUnit he
    rw [map_sub, hRed, hRed]
    exact (sub_ne_zero.mpr (fun h ↦ hxy (Subtype.ext h))).isUnit
  have hDivF : P ∣ F := Finset.prod_dvd_of_coprime (fun x _ y _ hn ↦ hCoprime hn)
    (fun x _ ↦ dvd_iff_isRoot.mpr (hR x))
  have hDivG : P ∣ G ^ b := by
    apply Finset.prod_dvd_of_coprime (fun x _ y _ hn ↦ hCoprime hn)
    intro x _
    rw [dvd_iff_isRoot, IsRoot.def, eval_pow]
    have hEval : ψ (G.eval (r x)) = 0 := by
      rw [← eval₂_at_apply, ← eval_map]
      change ((cutoffFallingPolynomial m).map z |>.map ψ).eval (ψ (r x)) = 0
      rw [Polynomial.map_map, show ψ.comp z = Int.castRingHom (ZMod p) from RingHom.ext_int _ _,
        hRed, falling_map, eval_prod]
      exact prod_eq_zero (mem_range.mpr (x.val.val_lt.trans_le hm)) (by simp)
    obtain ⟨a, ha⟩ := reduce_divisible he hEval
    rw [ha, mul_pow, ← Nat.cast_pow,
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ hb), zero_mul]
  obtain ⟨H, hFH⟩ := hDivF
  have hSepProduct : ((P.map ψ) * (H.map ψ)).Separable := by
    rw [← Polynomial.map_mul, ← hFH, hF]
    exact hSep
  have hCoprimeResidue : IsCoprime (H.map ψ) (G.map ψ) := by
    change IsCoprime (H.map ψ) (((cutoffFallingPolynomial m).map z).map ψ)
    rw [Polynomial.map_map, show ψ.comp z = Int.castRingHom (ZMod p) from RingHom.ext_int _ _, falling_map]
    apply IsCoprime.prod_right
    intro j _
    by_cases hj : (H.map ψ).IsRoot (j : ZMod p)
    · have hfRoot : f₀.IsRoot (j : ZMod p) := by
        rw [← hF, hFH, Polynomial.map_mul, IsRoot.def, eval_mul, show (H.map ψ).eval _ = 0 from hj, mul_zero]
      let x : ↥roots := ⟨j, Multiset.mem_toFinset.mpr ((mem_roots ((hf.map _).ne_zero)).mpr hfRoot)⟩
      have hx : X - C (j : ZMod p) ∣ P.map ψ := by
        dsimp only [P]
        rw [Polynomial.map_prod]
        have hX : (X - C (r x)).map ψ = X - C (j : ZMod p) := by
          rw [Polynomial.map_sub, map_X, map_C, hRed x]
        rw [← hX]
        exact dvd_prod_of_mem _ (mem_univ x)
      have hUnit := hSepProduct.isCoprime.isRelPrime hx (dvd_iff_isRoot.mpr hj)
      exact ((irreducible_X_sub_C _).not_isUnit hUnit).elim
    · exact (irreducible_X_sub_C (j : ZMod p)).coprime_iff_not_dvd.mpr
        (fun hd ↦ hj (dvd_iff_isRoot.mp hd)) |>.symm
  have hHG : IsCoprime H (G ^ b) := (lift_coprime he hCoprimeResidue).pow_right
  have hSpan : Ideal.span ({F, G ^ b} : Set Q[X]) = Ideal.span ({P} : Set Q[X]) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact Ideal.mem_span_singleton.mpr ⟨H, hFH⟩
      · exact Ideal.mem_span_singleton.mpr hDivG
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      obtain ⟨u, v, huv⟩ := hHG
      have hh : u * F + (v * P) * G ^ b = P := by
        rw [hFH]
        linear_combination P * huv
      rw [← hh]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  change Nat.card (Q[X] ⧸ Ideal.span ({F, G ^ b} : Set Q[X])) = _
  rw [hSpan]
  change Nat.card (AdjoinRoot P) = _
  have hDeg : P.natDegree = roots.card := by
    dsimp only [P]
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (r i))]
    simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_coe,
      Nat.cast_id]
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, AdjoinRoot.powerBasis'_dim, hDeg] using
    Nat.card_congr (AdjoinRoot.powerBasis' hMonic).basis.equivFun.toEquiv

#print axioms card_poly_cutoff_quotient_prime_power

end
end FieldTarget
