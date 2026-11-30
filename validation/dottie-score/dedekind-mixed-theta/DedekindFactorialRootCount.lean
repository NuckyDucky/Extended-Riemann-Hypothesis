import DedekindRationalLogDerivative
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Kummer–Dedekind identifies the degree-one contribution to the signed
prime window with distinct roots of a reduction of one integer polynomial. -/

namespace FieldTarget

open NumberField Polynomial Finset
open scoped NumberField

noncomputable section

private theorem monic_linear_form {F : Type*} [Field F] {g : F[X]} (hg : g.Monic)
    (hdeg : g.natDegree = 1) : X - C (-g.coeff 0) = g := by
  rw [map_neg, sub_neg_eq_add, ← hg.eq_X_add_C hdeg]

private theorem linearFactors_card_eq_roots {F : Type*} [Field F] [DecidableEq F]
    {f : F[X]} (hf : f ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter
      (fun g ↦ g.natDegree = 1)).card = f.roots.toFinset.card := by
  classical
  refine Finset.card_bij' (fun g _ ↦ -g.coeff 0) (fun x _ ↦ X - C x) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hmem, hdeg⟩ := mem_filter.mp hg
    obtain ⟨_, hMonic, hDvd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp
      (Multiset.mem_toFinset.mp hmem)
    rw [Multiset.mem_toFinset, mem_roots hf, ← dvd_iff_isRoot, monic_linear_form hMonic hdeg]
    exact hDvd
  · intro x hx
    have hRoot := (mem_roots hf).mp (Multiset.mem_toFinset.mp hx)
    exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hf).mpr
      ⟨irreducible_X_sub_C x, monic_X_sub_C x, dvd_iff_isRoot.mpr hRoot⟩),
      natDegree_X_sub_C x⟩
  · intro g hg
    obtain ⟨hmem, hdeg⟩ := mem_filter.mp hg
    exact monic_linear_form
      ((Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hmem)).2.1 hdeg
  · intro x _
    simp

variable (K : Type*) [Field K] [NumberField K]

/-- Outside the conductor exponent of an integral element, distinct roots
of its reduced minimal polynomial count exactly the degree-one primes. -/
theorem residueDegreeMass_one_eq_minpoly_roots (θ : 𝓞 K) {p : ℕ} [Fact p.Prime]
    (hgood : ¬ p ∣ RingOfIntegers.exponent θ) :
    residueDegreeMass K p 1 =
      ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
  classical
  have hp : p.Prime := Fact.out
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  let T := RingOfIntegers.monicFactorsMod θ p
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  have hMonic : ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Monic :=
    (minpoly.monic θ.isIntegral).map _
  let e₁ : ↥S ≃ I.primesOver (𝓞 K) :=
    Equiv.subtypeEquivRight (fun _ ↦ IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K))
  let e₂ : I.primesOver (𝓞 K) ≃ ↥T :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hgood
  let e := e₁.trans e₂
  have hDeg (P : ↥S) : P.val.inertiaDeg ℤ = (e P).val.natDegree := by
    have h := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hgood (e₂ (e₁ P)).property
    change (e₂.symm (e₂ (e₁ P))).val.inertiaDeg ℤ = _ at h
    have hVal : (e₁ P).val = P.val := rfl
    rw [Equiv.symm_apply_apply, hVal] at h
    exact h
  rw [residueDegreeMass_one, ← linearFactors_card_eq_roots hMonic.ne_zero]
  change (S.filter fun P ↦ P.inertiaDeg ℤ = 1).card = (T.filter fun Q ↦ Q.natDegree = 1).card
  refine Finset.card_bij (fun P hP ↦ (e ⟨P, (mem_filter.mp hP).1⟩).val) ?_ ?_ ?_
  · intro P hP
    let P' : ↥S := ⟨P, (mem_filter.mp hP).1⟩
    exact mem_filter.mpr ⟨(e P').property, (hDeg P').symm.trans (mem_filter.mp hP).2⟩
  · intro P hP Q hQ h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro Q hQ
    let Q' : ↥T := ⟨Q, (mem_filter.mp hQ).1⟩
    let P := e.symm Q'
    have he : e P = Q' := e.apply_symm_apply Q'
    have hP := hDeg P
    rw [he] at hP
    refine ⟨P.val, mem_filter.mpr ⟨P.property, hP.trans (mem_filter.mp hQ).2⟩, ?_⟩
    exact congrArg Subtype.val he

/-- One remainder, formed over the integers before reducing modulo any prime. -/
def fallingRemainder (f : ℤ[X]) (m : ℕ) : ℤ[X] :=
  (∏ j ∈ range m, (X - C (j : ℤ))) %ₘ f

/-- Update the remainder by one factor, keeping the same monic divisor. -/
theorem fallingRemainder_succ {f : ℤ[X]} (hf : f.Monic) (m : ℕ) :
    fallingRemainder f (m + 1) =
      (fallingRemainder f m * (X - C (m : ℤ))) %ₘ f := by
  let F : ℤ[X] := ∏ j ∈ range m, (X - C (j : ℤ))
  unfold fallingRemainder
  rw [prod_range_succ]
  apply modByMonic_eq_of_dvd_sub hf
  rw [← sub_mul]
  have h : f ∣ F - F %ₘ f := by
    simpa only [neg_sub] using dvd_neg.mpr (dvd_modByMonic_sub F f)
  exact dvd_mul_of_dvd_left h _

private theorem fallingRemainder_isRoot {p m : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hm : p ≤ m) {x : ZMod p}
    (hx : (f.map (Int.castRingHom (ZMod p))).IsRoot x) :
    ((fallingRemainder f m).map (Int.castRingHom (ZMod p))).IsRoot x := by
  let z := Int.castRingHom (ZMod p)
  let F : ℤ[X] := ∏ j ∈ range m, (X - C (j : ℤ))
  have hEval : (F.map z).eval x = 0 := by
    dsimp only [F]
    rw [Polynomial.map_prod, eval_prod]
    apply prod_eq_zero (mem_range.mpr (x.val_lt.trans_le hm))
    rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]
    change x - (((x.val : ℕ) : ℤ) : ZMod p) = 0
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have h := congrArg (fun q : (ZMod p)[X] ↦ q.eval x)
    (modByMonic_add_div (F.map z) (f.map z))
  change ((F %ₘ f).map z).eval x = 0
  rw [map_modByMonic z hf]
  change (f.map z).eval x = 0 at hx
  simpa only [eval_add, eval_mul, hx, zero_mul, add_zero, hEval] using h

/-- Take the distinct roots of the gcd so that repeated reductions of a
linear factor still contribute once. -/
def factorialGcdRootCount (f : ℤ[X]) (m p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let z := Int.castRingHom (ZMod p)
    (gcd (f.map z) ((fallingRemainder f m).map z)).roots.toFinset.card
  else 0

/-- The same integer remainder recovers the degree-one contribution at each
eligible prime at most its cutoff. Ramified roots are counted distinctly. -/
theorem residueDegreeMass_one_eq_factorialGcdRootCount (θ : 𝓞 K) {p m : ℕ}
    (hp : p.Prime) (hgood : ¬ p ∣ RingOfIntegers.exponent θ) (hm : p ≤ m) :
    residueDegreeMass K p 1 = factorialGcdRootCount (minpoly ℤ θ) m p := by
  let : Fact p.Prime := ⟨hp⟩
  let f := minpoly ℤ θ
  let z := Int.castRingHom (ZMod p)
  have hf : f.Monic := minpoly.monic θ.isIntegral
  have hn : f.map z ≠ 0 := (hf.map z).ne_zero
  have hg := gcd_ne_zero_of_left (b := (fallingRemainder f m).map z) hn
  rw [residueDegreeMass_one_eq_minpoly_roots K θ hgood, factorialGcdRootCount, dite_eq_left hp]
  congr 1
  ext x
  change x ∈ (f.map z).roots.toFinset ↔
    x ∈ (gcd (f.map z) ((fallingRemainder f m).map z)).roots.toFinset
  simp only [Multiset.mem_toFinset, mem_roots hn, mem_roots hg, ← dvd_iff_isRoot, _root_.dvd_gcd_iff]
  exact ⟨fun h ↦ ⟨h, dvd_iff_isRoot.mpr (fallingRemainder_isRoot hf hm
    (dvd_iff_isRoot.mp h))⟩, And.left⟩

#print axioms residueDegreeMass_one_eq_minpoly_roots
#print axioms fallingRemainder_succ
#print axioms residueDegreeMass_one_eq_factorialGcdRootCount

end
end FieldTarget
