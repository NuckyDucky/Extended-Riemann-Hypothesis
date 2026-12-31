import PrimeOrbRounding29
import PrimeOrbNear29
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
noncomputable section
namespace Orb30
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {I K : Type} {k : ℕ}

/-- Restriction to the support of a single monomial preserves its coefficient. -/
theorem support_cut (P : MvPolynomial I ℝ)
    (h : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x P = 0)
    (e : I →₀ ℕ) (he : e.support.card < k) :
    AddMonoidAlgebra.coeff P e = 0 := by
  let f : e.support → I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hz : killCompl hf P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    unfold killCompl
    rw [aeval_eq_eval₂Hom,map_eval₂Hom]
    have eq : (eval x).comp (algebraMap ℝ (MvPolynomial e.support ℝ)) = RingHom.id ℝ := by
      apply RingHom.ext
      intro r
      simp
    rw [eq,coe_eval₂Hom,eval₂_id]
    refine h e.support he _ ?_
    intro i hi
    have hn : i ∉ Set.range f := by
      rintro ⟨j,rfl⟩; exact hi j.property
    simp [hn]
  have he' : (↑e.support : Set I) ⊆ Set.range f := fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have H := coeff_killCompl (p:=P) (hf:=hf) (s:=Finsupp.comapDomain f e hf.injOn)
  rw [Finsupp.mapDomain_comapDomain f hf e he',hz] at H
  simpa using H.symm

theorem support_order (P : MvPolynomial I ℝ)
    (h : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x P = 0)
    (v : I → ℝ) (n : ℕ) (hn : n < k) :
    (eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) P).coeff n = 0 := by
  conv_lhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro e he
  have H : k ≤ e.support.card := by
    by_contra! hlt
    exact (mem_support_iff.mp he) (support_cut P h e hlt)
  have hd : n < ∑ i ∈ e.support, e i := by
    refine (hn.trans_le H).trans_le ?_
    simpa using sum_le_sum (s:=e.support) (f:=fun _ => (1:ℕ)) (g:=fun i => e i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  rw [eval₂Hom_monomial]
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_assoc]
  rw [Polynomial.coeff_mul_X_pow',ite_eq_right (by omega)]

theorem ordersupport [Fintype K] (W : K → I → ℤ) (P : MvPolynomial I ℤ)
    (h : ∀ (c : K → ℝ) (s : Finset I), s.card < k → ∀ x : I → ℝ,
      (∀ i ∉ s, x i = 0) →
      eval₂Hom (Int.castRingHom ℝ) (fun i => (∑ j, c j * W j i) + x i) P = 0)
    (c : K → ℝ) (v : I → ℝ) (n : ℕ) (hn : n < k) :
    (eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun i => Polynomial.C (∑ j, c j * W j i) + Polynomial.C (v i) * Polynomial.X) P).coeff n = 0 := by
  let Q := eval₂Hom (Int.castRingHom (MvPolynomial I ℝ))
    (fun i => C (∑ j, c j * (W j i:ℝ)) + X i) P
  have hQ : ∀ s : Finset I, s.card < k → ∀ x : I → ℝ, (∀ i ∉ s, x i = 0) → eval x Q = 0 := by
    intro s hs x hx
    unfold Q
    rw [map_eval₂Hom]
    refine Eq.trans (eval₂Hom_congr (Subsingleton.elim _ _) ?_ rfl) (h c s hs x hx)
    funext i
    simp only [map_add,eval_C,eval_X]
  have H := support_order Q hQ v n hn
  unfold Q at H
  rw [map_eval₂Hom] at H
  convert H using 3
  apply eval₂Hom_congr
  · exact Subsingleton.elim _ _
  · funext i
    simp only [map_add,eval₂Hom_C,eval₂Hom_X']
  · rfl
#print axioms support_cut
#print axioms support_order
#print axioms ordersupport
end Orb30
end
namespace PrimeOrb.Erasure
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 6000

variable {C B D w r : ℕ}

noncomputable def cell (a : Quad w) : Term w :=
  ⟨0,0,Nat.zero_le _,fun x _ _ => if x=a.1.1 then 1 else 0,
    fun x _ _ => if x=a.1.2 then 1 else 0,fun x _ _ => if x=a.2.1 then 1 else 0,
    fun x _ _ => if x=a.2.2 then 1 else 0,0⟩

theorem signs (a : Quad w) : Binary (cell a) := by
  simp only [Binary,cell]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;> split <;> norm_num

theorem delta (x a : Quad w) : read (cell a) x = if x = a then 1 else 0 := by
  simp [CylinderTest.read,cell,Term.contract,Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> rfl
end PrimeOrb.Erasure
noncomputable section
namespace Orb30
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables PrimeOrb
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
variable {w : ℕ}

noncomputable def swapped (w : ℕ) : Term w :=
  ⟨0,w,by omega, fun a _ t => if a=t then 1 else 0,
    fun b _ s => if b=s then 1 else 0, fun c _ s => if c=s then 1 else 0,
    fun d _ t => if d=t then 1 else 0,0⟩
noncomputable def adjacent (w : ℕ) : Term w :=
  ⟨w,0,by omega, fun a i _ => if a=i then 1 else 0,
    fun b i _ => if b=i then 1 else 0, fun c j _ => if c=j then 1 else 0,
    fun d j _ => if d=j then 1 else 0,0⟩

theorem binary_two (w : ℕ) : Binary (swapped w) ∧ Binary (adjacent w) := by
  constructor <;> refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;>
    dsimp only [swapped,adjacent] <;> split <;> norm_num
/-- Sparse displacements cost one legal column for each occupied coordinate. -/
theorem sparse_displacement {r R : ℕ} (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (F : (Quad w → ℝ) → ℝ)
    (h : ∀ (J : Type) [Fintype J] (W : J → Term w), Fintype.card J ≤ R →
      (∀ j, Binary (W j)) → ∀ c : J → ℝ, F (fun i => ∑ j, c j * CylinderTest.read (W j) i) = 0)
    (hr : r ≤ R) (c : Fin r → ℝ) (s : Finset (Quad w)) (hs : s.card < R-r+1)
    (x : Quad w → ℝ) (hx : ∀ i ∉ s, x i = 0) :
    F (fun i => (∑ j, c j * CylinderTest.read (t j) i) + x i) = 0 := by
  let J := Fin r ⊕ ↥s
  let W : J → Term w := Sum.elim t fun i => Erasure.cell i.val
  have hW (j : J) : Binary (W j) := by
    cases j with
    | inl i => exact ht i
    | inr i => exact Erasure.signs _
  have card : Fintype.card J ≤ R := by simp only [J,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]; omega
  refine Eq.trans (congrArg F ?_) (h J W card hW (Sum.elim c (fun j => x j.val)))
  funext i
  rw [Fintype.sum_sum_type]
  simp only [W,Sum.elim_inl,Sum.elim_inr,Erasure.delta,Int.cast_ite,Int.cast_one,Int.cast_zero,
    mul_ite,mul_one,mul_zero]
  by_cases hi : i ∈ s
  · rw [sum_eq_single (⟨i,hi⟩ : ↥s)]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Subtype.ext h.symm))
    · simp
  · rw [hx i hi, sum_eq_zero (s:=univ) (f:=fun j : ↥s => if i = j.val then x j.val else 0)]
    intro j _
    have neq : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
    simp [neq]

open MvPolynomial PrimeOrb.IntegerWalk
variable {I K : Type} [Fintype K]
def along (W : K → I → ℤ) (P : MvPolynomial I ℤ) (k : ℕ) : Prop :=
  ∀ (c : K → ℝ) (v : I → ℝ) (n : ℕ), n < k →
    (eval₂Hom (Int.castRingHom (Polynomial ℝ))
      (fun i => Polynomial.C (∑ j, c j * W j i) + Polynomial.C (v i) * Polynomial.X) P).coeff n = 0


/-- Pad to exactly R columns. Dummy columns have zero real coefficient. -/
theorem pad {R : ℕ} (F : (Quad w → ℝ) → ℝ)
    (h : ∀ W : Fin R → Term w, (∀ j, Binary (W j)) → ∀ c : Fin R → ℝ,
      F (fun i => ∑ j, c j * CylinderTest.read (W j) i) = 0)
    (J : Type) [Fintype J] (W : J → Term w) (hj : Fintype.card J ≤ R)
    (hb : ∀ j, Binary (W j)) (c : J → ℝ) :
    F (fun i => ∑ j, c j * CylinderTest.read (W j) i) = 0 := by
  let T := J ⊕ Fin (R-Fintype.card J)
  let e : Fin R ≃ T := Fintype.equivOfCardEq (by
    simp only [T,Fintype.card_sum,Fintype.card_fin]; omega)
  let U : T → Term w := Sum.elim W (fun _ => swapped w)
  let b : T → ℝ := Sum.elim c (fun _ => 0)
  have hu (j : T) : Binary (U j) := by
    cases j with
    | inl a => exact hb a
    | inr a => exact (binary_two w).1
  refine Eq.trans (congrArg F ?_) (h (U ∘ e) (fun j => hu _) (b ∘ e))
  funext i
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun j => b j * CylinderTest.read (U j) i)]
  simp [T,U,b,Fintype.sum_sum_type]

theorem legal_order {r R : ℕ} (P : MvPolynomial (Quad w) ℤ)
    (h : ∀ W : Fin R → Term w, (∀ j, Binary (W j)) → ∀ c : Fin R → ℝ,
      eval₂Hom (Int.castRingHom ℝ) (fun i => ∑ j, c j * CylinderTest.read (W j) i) P = 0)
    (t : Fin r → Term w) (ht : ∀ j, Binary (t j)) (hr : r ≤ R) :
    along (lists t) P (R-r+1) :=
  ordersupport _ _ (sparse_displacement t ht
    (fun x => eval₂Hom (Int.castRingHom ℝ) x P) (pad (w:=w) (R:=R) (fun x => eval₂Hom (Int.castRingHom ℝ) x P) h) hr)
#print axioms pad
#print axioms legal_order
end Orb30
end


