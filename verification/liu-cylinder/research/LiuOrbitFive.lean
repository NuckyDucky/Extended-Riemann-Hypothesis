import LiuOrientationTwo
import Mathlib.FieldTheory.Finite.Extension

/-! Liu, p. 103. The five roots in the quotient modulo 4 and in its residue field.
The finite calculation and the identification of arithmetic roots are separate. -/
namespace CylinderWeilTrace.Liu.Orientation.Two
open Polynomial Equiv Equiv.Perm
noncomputable section

abbrev f₂ : Polynomial (ZMod 2) := quintic X

/-- Rabin's test in degree five. The only proper divisor of the degree is one. -/
theorem irreducible_two : Irreducible f₂ := by
  have hd : f₂.natDegree = 5 := by unfold f₂ quintic; compute_degree!
  have hc : (2 : Polynomial (ZMod 2)) = 0 := by
    simpa only [_root_.map_ofNat, map_zero] using
      congrArg (C : ZMod 2 →+* Polynomial (ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime, hd,
    Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨by decide, ?_, ?_⟩
  · change f₂ ∣ X^32 - X
    refine ⟨X^27 + X^25 + X^24 + X^22 + X^20 + X^16 + X^15 + X^14 + X^12 +
      X^11 + X^10 + X^9 + X^8 + X^5 + X^2 + X, ?_⟩
    unfold f₂ quintic
    grind only
  · intro m hm hne
    have he := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm).resolve_right hne
    subst m
    refine ⟨1, X^3 + X^2 + 1, ?_⟩
    unfold f₂ quintic
    grind only

theorem irreducible_int : Irreducible (quintic (X : Polynomial ℤ)) := by
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    (by unfold quintic; monicity!)
  unfold quintic
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X]
  exact irreducible_two

theorem irreducible_rat : Irreducible (quintic (X : Polynomial ℚ)) := by
  have hm : (quintic (X : Polynomial ℤ)).Monic := by unfold quintic; monicity!
  have h := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp irreducible_int
  unfold quintic at *
  simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X] using h

abbrev F := AdjoinRoot f₂
local instance : Fact (Irreducible f₂) := ⟨irreducible_two⟩

def reduceCoeff : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem map_f : f.map reduceCoeff = f₂ := by
  unfold f f₂ quintic
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_ofNat, Polynomial.map_X]

def reduce : Q →+* F := AdjoinRoot.map reduceCoeff f f₂ (by rw [map_f])

theorem reduce_mk (p : Polynomial (ZMod 4)) :
    reduce (AdjoinRoot.mk f p) = AdjoinRoot.mk f₂ (p.map reduceCoeff) := by
  unfold reduce AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

private theorem coeff_kernel (x : ZMod 4) (h : reduceCoeff x = 0) : (2 : ZMod 4) ∣ x := by
  have hi : ∀ a : ZMod 4, reduceCoeff a = 0 → a = 0 ∨ a = 2 := by decide
  rcases hi x h with rfl|rfl
  · exact dvd_zero _
  · exact dvd_refl _

theorem reduce_zero_iff (x : Q) : reduce x = 0 ↔ (2 : Q) ∣ x := by
  constructor
  · obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g := f) x
    rw [reduce_mk, AdjoinRoot.mk_eq_zero]
    rintro ⟨q,hq⟩
    obtain ⟨t,rfl⟩ := Polynomial.map_surjective reduceCoeff
      (ZMod.ringHom_surjective _) q
    have hz : (p - f*t).map reduceCoeff = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, map_f, hq, sub_self]
    have hd : C (2 : ZMod 4) ∣ p - f*t := by
      rw [C_dvd_iff_dvd_coeff]
      intro n
      apply coeff_kernel
      rw [← Polynomial.coeff_map, hz, coeff_zero]
    have h := _root_.map_dvd (AdjoinRoot.mk f) hd
    simpa only [_root_.map_ofNat, _root_.map_sub, _root_.map_mul, AdjoinRoot.mk_self,
      zero_mul, sub_zero] using h
  · rintro ⟨y,rfl⟩
    have hz : (2 : F) = 0 := by
      simpa only [_root_.map_ofNat, map_zero] using
        congrArg (AdjoinRoot.of f₂) (show (2 : ZMod 2) = 0 by decide)
    rw [_root_.map_mul, _root_.map_ofNat, hz, zero_mul]

/-- The ordered orbit starts at the class of X. -/
def orbit (i : ZMod 5) : Q := (subst ^ i.val) root

theorem orbit_zero : orbit 0 = root := rfl

theorem orbit_det : (Matrix.vandermonde fun i : Fin 5 => orbit i).det = 69457 :=
  quotient_det.trans discriminant_root.symm

theorem map_quintic {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (x : R) :
    φ (quintic x) = quintic (φ x) := by
  unfold quintic
  simp only [_root_.map_pow, _root_.map_mul, _root_.map_add, _root_.map_sub, _root_.map_ofNat]

theorem orbit_root (i : ZMod 5) : quintic (orbit i) = 0 := by
  change quintic ((subst ^ i.val).toRingHom root) = 0
  rw [← map_quintic, root_eq, map_zero]

theorem orbit_shift (i : ZMod 5) : orbit (shift i) = lift (orbit i) := by
  have hs : (shift i).val = (i.val+1)%5 := by
    rw [show shift i = i+1 from add_comm _ _, ZMod.val_add, show (1 : ZMod 5).val = 1 by decide]
  have h₅ := pow_orderOf_eq_one subst
  rw [subst_order] at h₅
  unfold orbit
  rw [hs, ← pow_eq_pow_mod (i.val+1) h₅, subst_pow, subst_pow, Function.iterate_succ_apply']

theorem orbit_square (i : ZMod 5) : (2 : Q) ∣ orbit (shift i) - (orbit i)^2 :=
  by rw [orbit_shift]; exact ⟨_,lifts_square _⟩

theorem orbit_injective : Function.Injective orbit := by
  intro i j h
  by_contra hne
  have hz : (Matrix.vandermonde fun k : Fin 5 => orbit k).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := i) (j := j) hne
    funext k
    exact congrArg (fun u => u ^ k.val) h
  rw [orbit_det, discriminant_root] at hz
  exact signs_ne (by rw [hz,neg_zero])

theorem reduce_eq_iff (x y : Q) : reduce x = reduce y ↔ (2 : Q) ∣ x - y := by
  rw [← sub_eq_zero, ← _root_.map_sub, reduce_zero_iff]

theorem distinct_mod_two : Function.Injective (fun i => reduce (orbit i)) := by
  intro i j h
  apply orbit_injective
  exact root_unique _ _ four_eq (orbit_root j) (orbit_root i) ((reduce_eq_iff _ _).mp h)

theorem residue_roots (x : F) :
    quintic x = 0 ↔ ∃! i : ZMod 5, reduce (orbit i) = x := by
  classical
  let P := quintic (X : Polynomial F)
  have hd : P.natDegree = 5 := by unfold P quintic; compute_degree!
  have hne : P ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    contradiction
  have hmem (y : F) : y ∈ P.roots.toFinset ↔ quintic y = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hne]
    change evalRingHom y (quintic X) = 0 ↔ _
    rw [map_quintic, show evalRingHom y X = y from eval_X]
  have hr (i : ZMod 5) : quintic (reduce (orbit i)) = 0 := by
    rw [← map_quintic, orbit_root, map_zero]
  let s := Finset.univ.image fun i => reduce (orbit i)
  have he : s = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact (hmem _).mpr (hr i)
    · have hs : s.card = 5 := by
        unfold s
        rw [Finset.card_image_of_injective _ distinct_mod_two, Finset.card_univ, ZMod.card]
      rw [hs, ← hd]
      exact P.roots.toFinset_card_le.trans P.card_roots'
  constructor
  · intro hx
    have hx' : x ∈ s := he.symm ▸ (hmem x).mpr hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx'
    exact ⟨i,hi,fun j hj => distinct_mod_two (hj.trans hi.symm)⟩
  · rintro ⟨i,rfl,_⟩
    exact hr i

/-- Exhaustion in the non-domain Q follows from exhaustion in its residue
field and uniqueness of the lift for each root. -/
theorem all_roots (x : Q) : quintic x = 0 ↔ ∃! i : ZMod 5, orbit i = x := by
  constructor
  · intro hx
    have h : quintic (reduce x) = 0 := by rw [← map_quintic, hx, map_zero]
    obtain ⟨i,hi,_⟩ := (residue_roots _).mp h
    have he := root_unique _ _ four_eq hx (orbit_root i) ((reduce_eq_iff _ _).mp hi)
    exact ⟨i,he,fun j hj => orbit_injective (hj.trans he.symm)⟩
  · rintro ⟨i,rfl,_⟩
    exact orbit_root i

/-- Any ordering with a nonzero determinant is a permutation of the
explicit orbit. -/
theorem ordering (r : ZMod 5 → Q) (hf : ∀ i, quintic (r i) = 0)
    (hn : (Matrix.vandermonde fun i : Fin 5 => r i).det ≠ 0) :
    ∃ p : S, ∀ i, r i = orbit (p i) := by
  choose p hp using fun i => ((all_roots _).mp (hf i)).exists
  have hi : Function.Injective p := by
    intro i j he
    by_contra hne
    apply hn
    apply Matrix.det_zero_of_row_eq (i := i) (j := j) hne
    funext k
    have h : r i = r j := (hp i).symm.trans ((congrArg orbit he).trans (hp j))
    exact congrArg (fun u => u ^ k.val) h
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩),
    fun i => (hp i).symm⟩

def squares (r : ZMod 5 → Q) (g : S) : Prop :=
  ∀ i, (2 : Q) ∣ r (g i) - (r i)^2

/-- A signed reference determinant yields the unique squaring permutation.
Uniqueness ranges over the whole symmetric group. -/
theorem ordered_frobenius (r : ZMod 5 → Q) (hf : ∀ i, quintic (r i) = 0)
    (hD : (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457 ∨
      (Matrix.vandermonde fun i : Fin 5 => r i).det = -69457) :
    ∃ g : A, squares r g.val ∧ (∀ h : S, squares r h → h = g.val) ∧
      orderOf g.val = 5 ∧
      (IsConj base g ↔ (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457) ∧
      (IsConj (base^2) g ↔ (Matrix.vandermonde fun i : Fin 5 => r i).det = -69457) := by
  let D := (Matrix.vandermonde fun i : Fin 5 => r i).det
  have hd : D ≠ -D := by
    change D = 69457 ∨ D = -69457 at hD
    rcases hD with h|h
    · rw [h,discriminant_root]
      exact signs_ne
    · rw [h,discriminant_root,neg_neg]
      exact Ne.symm signs_ne
  obtain ⟨p,hp⟩ := ordering r hf (by
    intro h
    exact hd (by unfold D; rw [h,neg_zero]))
  let g : A := ⟨p⁻¹ * shift * p, mem_alternatingGroup.mpr (by
    rw [_root_.map_mul, _root_.map_mul, map_inv, shift_even, mul_one, inv_mul_cancel])⟩
  have hg : squares r g.val := by
    intro i
    rw [hp, hp i]
    change (2 : Q) ∣ orbit (p (p.symm (shift (p i)))) - (orbit (p i))^2
    rw [Equiv.apply_symm_apply]
    exact orbit_square _
  have hu (h : S) (hh : squares r h) : h = g.val := by
    apply Equiv.Perm.ext
    intro i
    apply p.injective
    apply orbit_injective
    rw [← hp, ← hp]
    exact (lift_of_square _ _ four_eq (hf i) (hf _) (hh i)).trans
      (lift_of_square _ _ four_eq (hf i) (hf _) (hg i)).symm
  have ho : orderOf g.val = 5 := (is_five_cycle _).mp
    (isConj_iff.mpr ⟨p⁻¹,by rw [inv_inv]⟩)
  refine ⟨g,hg,hu,ho,?_⟩
  have hv : (Matrix.vandermonde fun i : Fin 5 => r ((g.val^i.val) 0)).det = 69457 := by
    simp only [transport r hf hg]
    exact (determinant _ four_eq (hf 0)).trans discriminant_root.symm
  obtain ⟨hpos,hneg⟩ := decode_vandermonde r ho 0 D rfl hd
  change (IsConj base g ↔ D = 69457) ∧ (IsConj (base^2) g ↔ D = -69457)
  rw [hv] at hpos hneg
  exact ⟨hpos.symm.trans eq_comm,hneg.symm.trans (by
    constructor <;> intro h <;> rw [h, neg_neg])⟩

/-- Reduction of the monogenic integer algebra at each of the five roots. -/
abbrev integerPolynomial : Polynomial ℤ := quintic X

def specialization (i : ZMod 5) : AdjoinRoot integerPolynomial →+* Q :=
  AdjoinRoot.lift (Int.castRingHom Q) (orbit i) (by
    change aeval (orbit i) (quintic (X : Polynomial ℤ)) = 0
    unfold quintic
    simp only [_root_.map_pow, _root_.map_mul, _root_.map_sub, _root_.map_add,
      _root_.map_ofNat, aeval_X]
    exact orbit_root i)

theorem specialize_root (i : ZMod 5) :
    specialization i (AdjoinRoot.root integerPolynomial) = orbit i :=
  AdjoinRoot.lift_root _

theorem specialization_shift (i : ZMod 5) :
    subst.toRingHom.comp (specialization i) = specialization (shift i) := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  rw [RingHom.comp_apply, specialize_root, specialize_root, orbit_shift]
  change subst ((subst ^ i.val) root) = lift ((subst ^ i.val) root)
  rw [← AlgHom.mul_apply, ← pow_succ', subst_pow, subst_pow, Function.iterate_succ_apply']

theorem all_specializations (φ : AdjoinRoot integerPolynomial →+* Q) :
    ∃! i : ZMod 5, specialization i = φ := by
  have hq : quintic (AdjoinRoot.root integerPolynomial) = 0 := by
    have h : AdjoinRoot.mk integerPolynomial (quintic X) = 0 := AdjoinRoot.mk_self
    rw [map_quintic, AdjoinRoot.mk_X] at h
    exact h
  have h : quintic (φ (AdjoinRoot.root integerPolynomial)) = 0 := by
    rw [← map_quintic, hq, map_zero]
  obtain ⟨i,hi,hu⟩ := (all_roots _).mp h
  refine ⟨i, AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ((specialize_root i).trans hi), ?_⟩
  intro j hj
  apply hu
  rw [← hj, specialize_root]

/-- A reduction of an ordered set of integral roots determines its Frobenius
permutation, including the sign of its A₅ class. The supplied map is on the
ring of integral data, without any map from a number field to characteristic 4. -/
theorem arithmetic_ordering {B : Type} [CommRing B] (φ : B →+* Q) (r : ZMod 5 → B)
    (hf : ∀ i, quintic (r i) = 0)
    (hD : (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457 ∨
      (Matrix.vandermonde fun i : Fin 5 => r i).det = -69457) :
    ∃ g : A, squares (φ ∘ r) g.val ∧ (∀ h : S, squares (φ ∘ r) h → h = g.val) ∧
      orderOf g.val = 5 ∧
      (IsConj base g ↔ (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457) ∧
      (IsConj (base^2) g ↔ (Matrix.vandermonde fun i : Fin 5 => r i).det = -69457) := by
  have hr (i : ZMod 5) : quintic ((φ ∘ r) i) = 0 := by
    rw [Function.comp_apply, ← map_quintic, hf, map_zero]
  let D := (Matrix.vandermonde fun i : Fin 5 => r i).det
  let E := (Matrix.vandermonde fun i : Fin 5 => (φ ∘ r) i).det
  have he : E = φ D := by
    unfold E D
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
      _root_.map_pow]
    rfl
  change D = 69457 ∨ D = -69457 at hD
  have hd : E = 69457 ∨ E = -69457 := by
    rw [he]
    rcases hD with h|h
    · left
      rw [h, _root_.map_ofNat]
    · right
      rw [h, _root_.map_neg, _root_.map_ofNat]
  obtain ⟨g,hg,hu,ho,hpos,hneg⟩ := ordered_frobenius (φ ∘ r) hr hd
  refine ⟨g,hg,hu,ho,?_⟩
  rw [hpos,hneg]
  change (E = 69457 ↔ D = 69457) ∧ (E = -69457 ↔ D = -69457)
  have hsep : (69457 : B) ≠ -69457 := by
    intro h
    have h' := congrArg φ h
    rw [_root_.map_neg, _root_.map_ofNat, discriminant_root] at h'
    exact signs_ne h'
  rw [he]
  rcases hD with h|h
  · rw [h,_root_.map_ofNat]
    simp [hsep, discriminant_root, signs_ne]
  · rw [h,_root_.map_neg,_root_.map_ofNat]
    simp [Ne.symm hsep, discriminant_root, Ne.symm signs_ne]

#print axioms irreducible_two
#print axioms irreducible_int
#print axioms irreducible_rat
#print axioms reduce_mk
#print axioms reduce_zero_iff
#print axioms orbit_zero
#print axioms orbit_det
#print axioms map_quintic
#print axioms orbit_root
#print axioms orbit_shift
#print axioms orbit_square
#print axioms orbit_injective
#print axioms reduce_eq_iff
#print axioms distinct_mod_two
#print axioms residue_roots
#print axioms all_roots
#print axioms ordering
#print axioms ordered_frobenius
#print axioms specialize_root
#print axioms specialization_shift
#print axioms all_specializations
#print axioms arithmetic_ordering

end
end CylinderWeilTrace.Liu.Orientation.Two
