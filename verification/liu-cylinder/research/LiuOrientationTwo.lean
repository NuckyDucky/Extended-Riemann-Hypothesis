import LiuOrientation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Liu, p. 103. The lift at 2, computed in (ℤ/4ℤ)[X]/(f).
The arithmetic interpretation of the permutation is separate from the ring computation. -/
namespace CylinderWeilTrace.Liu.Orientation.Two
open Polynomial Equiv.Perm
noncomputable section
variable {R : Type} [CommRing R]

def quintic (x : R) : R := x^5 - 19*x^3 - x^2 + 25*x - 9

def lift (x : R) : R := 2*x^3 + 3*x^2 + 2*x

theorem lifts_square (x : R) : lift x - x^2 = 2*(x^3 + x^2 + x) := by
  unfold lift
  ring

theorem preserves (x : R) (hc : (4 : R) = 0) (hf : quintic x = 0) :
    quintic (lift x) = 0 := by
  unfold quintic at *
  unfold lift
  grind only

/-- Two roots congruent modulo 2 are equal modulo 4. The first identity
is the first-order Taylor expansion. The second uses (1 + X³)f' + X²f ≡ 1
modulo 2. -/
theorem root_unique (x y : R) (hc : (4 : R) = 0) (hx : quintic x = 0) (hy : quintic y = 0)
    (h : (2 : R) ∣ y - x) : y = x := by
  obtain ⟨z,hz⟩ := h
  replace hz := sub_eq_iff_eq_add.mp hz
  subst y
  unfold quintic at hx hy
  have hd : 2*z*(x^4+x^2+1) = 0 := by
    linear_combination hy - hx - (z*(2*x^4-29*x^2-x+12) +
      z^2*(10*x^3-57*x-1) + 2*z^3*(10*x^2-19) + 20*x*z^4 + 8*z^5)*hc
  linear_combination (1+x^3)*hd + (2*z*x^2)*hx - z*(x^7-9*x^5+13*x^3-4*x^2)*hc

theorem lift_of_square (x y : R) (hc : (4 : R) = 0) (hx : quintic x = 0)
    (hy : quintic y = 0) (hsq : (2 : R) ∣ y - x^2) : y = lift x := by
  apply root_unique _ _ hc (preserves x hc hx) hy
  have h := dvd_sub hsq (show (2 : R) ∣ lift x - x^2 from ⟨_,lifts_square x⟩)
  rwa [sub_sub_sub_cancel_right] at h

theorem powers (x : R) (hc : (4 : R) = 0) (hf : quintic x = 0) :
    lift^[2] x = x^4 + 2*x^3 + 2*x ∧
    lift^[3] x = 2*x^4 + x^3 + 2*x^2 + 1 ∧
    lift^[4] x = x^4 - x^3 - x^2 - x - 1 ∧
    lift^[5] x = x := by
  unfold quintic at hf
  have h₂ : lift^[2] x = x^4 + 2*x^3 + 2*x := by
    change lift (lift x) = _
    unfold lift
    grind only
  have h₃ : lift^[3] x = 2*x^4 + x^3 + 2*x^2 + 1 := by
    change lift (lift^[2] x) = _
    rw [h₂]
    unfold lift
    grind only
  have h₄ : lift^[4] x = x^4 - x^3 - x^2 - x - 1 := by
    change lift (lift^[3] x) = _
    rw [h₃]
    unfold lift
    grind only
  refine ⟨h₂,h₃,h₄,?_⟩
  change lift (lift^[4] x) = _
  rw [h₄]
  unfold lift
  grind only

private theorem det_five (z : Fin 5 → R) :
    (Matrix.vandermonde z).det =
      (z 1-z 0)*(z 2-z 0)*(z 3-z 0)*(z 4-z 0)*
      (z 2-z 1)*(z 3-z 1)*(z 4-z 1)*(z 3-z 2)*(z 4-z 2)*(z 4-z 3) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_five]
  have he₀ : (Finset.Ioi (0 : Fin 5)) = {1,2,3,4} := by decide
  have he₁ : (Finset.Ioi (1 : Fin 5)) = {2,3,4} := by decide
  have he₂ : (Finset.Ioi (2 : Fin 5)) = {3,4} := by decide
  have he₃ : (Finset.Ioi (3 : Fin 5)) = {4} := by decide
  have he₄ : (Finset.Ioi (4 : Fin 5)) = ∅ := by decide
  simp [he₀, he₁, he₂, he₃, he₄, mul_assoc]

theorem determinant (x : R) (hc : (4 : R) = 0) (hf : quintic x = 0) :
    (Matrix.vandermonde fun i : Fin 5 => lift^[i.val] x).det = 1 := by
  rw [det_five]
  change (lift x-x)*(lift^[2] x-x)*(lift^[3] x-x)*(lift^[4] x-x)*
    (lift^[2] x-lift x)*(lift^[3] x-lift x)*(lift^[4] x-lift x)*
    (lift^[3] x-lift^[2] x)*(lift^[4] x-lift^[2] x)*(lift^[4] x-lift^[3] x) = 1
  obtain ⟨h₂,h₃,h₄,_⟩ := powers x hc hf
  rw [h₂,h₃,h₄]
  unfold quintic at hf
  unfold lift
  grind only

abbrev f : Polynomial (ZMod 4) := quintic X
abbrev Q := AdjoinRoot f
abbrev root : Q := AdjoinRoot.root f

theorem root_eq : quintic root = 0 := by
  have h : AdjoinRoot.mk f (quintic X) = 0 := AdjoinRoot.mk_self
  unfold quintic at *
  simpa only [map_pow, map_mul, map_sub, map_add, map_ofNat, AdjoinRoot.mk_X] using h

theorem four_eq : (4 : Q) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of f) (show (4 : ZMod 4) = 0 by decide)

theorem signs_ne : (1 : Q) ≠ -1 := by
  let : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  have hm : f.Monic := by unfold f quintic; monicity!
  have hn : f.natDegree = 5 := by unfold f quintic; compute_degree!
  have hd : 0 < f.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hn]
    norm_num
  have hi := AdjoinRoot.of.injective_of_monic_of_degree_pos hm hd
  intro h
  apply (by decide : (1 : ZMod 4) ≠ -1)
  apply hi
  rw [map_one, map_neg, map_one]
  exact h

/-- The polynomial substitution as an endomorphism of the actual quotient. -/
def subst : Q →ₐ[ZMod 4] Q :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod 4) Q) (lift root) (by
    change aeval (lift root) (quintic X) = 0
    unfold quintic
    simp only [map_pow, map_mul, map_sub, map_add, map_ofNat, aeval_X]
    exact preserves root four_eq root_eq)

theorem subst_root : subst root = lift root :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem subst_pow (k : ℕ) : (subst ^ k) root = lift^[k] root := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, AlgHom.mul_apply, subst_root, Function.iterate_succ_apply', ← ih]
    unfold lift
    simp only [map_add, map_mul, map_pow, map_ofNat]

theorem quotient_det :
    (Matrix.vandermonde fun i : Fin 5 => (subst ^ i.val) root).det = 1 := by
  simp only [subst_pow]
  exact determinant root four_eq root_eq

theorem subst_order : orderOf subst = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply AdjoinRoot.algHom_ext
    exact (subst_pow 5).trans (powers root four_eq root_eq).2.2.2
  · intro he
    have hd := quotient_det
    rw [he] at hd
    simp only [one_pow, AlgHom.one_apply] at hd
    simp only [det_five, sub_self, zero_mul] at hd
    exact signs_ne (by rw [← hd, neg_zero])

theorem discriminant_root : (69457 : Q) = 1 := by
  have hc := four_eq
  grind only

/-- Squaring modulo 2 identifies every power on the labeled roots. -/
theorem transport (r : ZMod 5 → Q) {g : S} (hf : ∀ i, quintic (r i) = 0)
    (hsq : ∀ i, (2 : Q) ∣ r (g i) - (r i)^2) (x : ZMod 5) (n : ℕ) :
    r ((g ^ n) x) = lift^[n] (r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, Function.iterate_succ_apply', ← ih]
    exact lift_of_square _ _ four_eq (hf _) (hf _) (hsq _)

theorem permutation_order (r : ZMod 5 → Q) {g : S}
    (hD : (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457)
    (hf : ∀ i, quintic (r i) = 0) (hsq : ∀ i, (2 : Q) ∣ r (g i) - (r i)^2) :
    orderOf g = 5 := by
  have hi : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hz : (Matrix.vandermonde fun k : Fin 5 => r k).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := i) (j := j) hne
      funext k
      exact congrArg (fun u => u ^ k.val) hij
    rw [hD, discriminant_root] at hz
    exact signs_ne (by rw [hz, neg_zero])
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Equiv.Perm.ext
    intro y
    apply hi
    rw [transport r hf hsq, Equiv.Perm.one_apply]
    exact (powers (r y) four_eq (hf y)).2.2.2
  · intro hg
    have hd : (Matrix.vandermonde fun i : Fin 5 => r ((g ^ i.val) 0)).det = 1 := by
      simp only [transport r hf hsq]
      exact determinant (r 0) four_eq (hf 0)
    rw [hg] at hd
    simp only [one_pow, Equiv.Perm.one_apply, det_five, sub_self, zero_mul] at hd
    exact signs_ne (by rw [← hd, neg_zero])

/-- The arithmetic input consists of roots in the quotient, a reference
ordering with Vandermonde +69457 and a permutation acting by squaring
modulo 2. Its order and the lifted action follow from those data. -/
theorem plus_class (r : ZMod 5 → Q) {g : A}
    (hD : (Matrix.vandermonde fun i : Fin 5 => r i).det = 69457)
    (hf : ∀ i, quintic (r i) = 0) (hsq : ∀ i, (2 : Q) ∣ r (g.val i) - (r i)^2) :
    IsConj base g ∧ orientation g.val = 1 := by
  have hg := permutation_order r hD hf hsq
  have hd : (Matrix.vandermonde fun i : Fin 5 => r ((g.val ^ i.val) 0)).det = 1 := by
    simp only [transport r hf hsq]
    exact determinant (r 0) four_eq (hf 0)
  have h := (decode_vandermonde r hg 0 1 (hD.trans discriminant_root) signs_ne).1.mp hd
  exact ⟨h,(two_classes hg).1.mp h⟩

#print axioms lifts_square
#print axioms preserves
#print axioms root_unique
#print axioms lift_of_square
#print axioms powers
#print axioms determinant
#print axioms root_eq
#print axioms four_eq
#print axioms signs_ne
#print axioms subst_root
#print axioms subst_pow
#print axioms quotient_det
#print axioms subst_order
#print axioms discriminant_root
#print axioms transport
#print axioms permutation_order
#print axioms plus_class

end
end CylinderWeilTrace.Liu.Orientation.Two
