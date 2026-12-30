import PrimeOrbDeterminant29
import PrimeOrbChain29

/-!
# A sharp height threshold for a particular independent family

Every column uses the legal split (w-1,1). The target has a unit separator.
Reading the first column while killing all the others entails
one forced integer recurrence per successor. The resulting threshold holds
for the oriented integral, including exchanges of arbitrary complete scans.
-/
noncomputable section
namespace PrimeOrb.Chain
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Determinant PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w C : ℕ}

def unitAt (x y : Quad w) : ℤ := if y = x then 1 else 0

theorem eval (x : Quad w) (f : Quad w → ℤ) : pairing (unitAt x) f = f x := by
  simp [unitAt,pairing]

theorem unit_separator (hw : 3 ≤ w) : Separates 0 (family w) := by
  let u : Label w := ⟨1, by have := Minor.card_le hw; omega⟩
  let q : Quad w := ((u,0),(u,0))
  have away (i : Fin (w+2)) : unitAt q (P hw i) = 0 := by
    have ne : P hw i ≠ q := fun h => (by decide : (0:ℕ) ≠ 1)
      (congrArg (fun x : Quad w => x.2.1.val) h)
    exact ite_eq_right ne
  refine ⟨unitAt q,fun x => ?_,fun i => ?_,?_⟩
  · unfold unitAt
    split <;> simp
  · change pairing (unitAt q) (read (family w i)) = 0
    cases i using Fin.cases with
    | zero => rw [origin hw,away]
    | succ j => rw [successor hw,away,away,mul_zero,sub_zero]
  · change pairing (unitAt q) target ≠ 0
    rw [eval]
    simp [target,q]

theorem upper (hw : 3 ≤ w) (x y : Fin (w+2)) (h : y ≤ x) :
    read (family w y) (P hw x) = if y=x then 1 else 0 := by
  have eq (i : Fin (w+2)) : unitAt (P hw x) (P hw i) = if i=x then 1 else 0 := by
    have inj : Function.Injective (P hw) :=
      fun _ _ e => Fin.ext (congrArg (fun a : Quad w => a.1.1.val) e)
    simp only [unitAt,inj.eq_iff]
  rw [← eval (P hw x) (read (family w y))]
  cases y using Fin.cases with
  | zero => rw [origin hw,eq]
  | succ i =>
    have lt : i.castSucc < i.succ := Nat.lt_succ_self i.val
    have ne : i.castSucc ≠ x := ne_of_lt (lt.trans_le h)
    rw [successor hw,eq,eq,ite_eq_right ne,mul_zero,sub_zero]

theorem independent (hw : 3 ≤ w) : LinearIndependent ℚ (col (family w)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c rel i
  by_contra ne
  let s := univ.filter (fun j => c j ≠ 0)
  have ns : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨x,hx,top⟩ := exists_max_image s id ns
  have e := congrFun rel (P hw x)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,col] at e
  rw [sum_eq_single_of_mem x (mem_univ _)] at e
  · rw [upper hw x x le_rfl,ite_eq_left (rfl : x = x),Int.cast_one,mul_one] at e
    exact (mem_filter.mp hx).2 e
  · intro y _ h
    by_cases z : c y = 0
    · rw [z,zero_mul]
    · have le : y ≤ x := top y (mem_filter.mpr ⟨mem_univ _,z⟩)
      rw [upper hw x y le,ite_eq_right h,Int.cast_zero,mul_zero]

theorem exact_cost (hw : 3 ≤ w) (C : ℕ) :
    Oriented C (family w) 0 ↔ 2*w ≤ C := by
  have sep : Separates C (family w) := larger (unit_separator hw) (Nat.zero_le _)
  rw [at_height (family w) 0 sep]
  change (∃ f, masks C (family w) 0 f ∧ pairing f (read (family w 0)) ≠ 0) ↔ _
  rw [threshold hw]
  have sub : w-1+1 = w := by omega
  have e : 2*(w-1)*(w+1) + 2 = 2*w*w := by
    generalize w-1 = j at sub ⊢
    rw [← sub]
    ring
  constructor
  · intro h
    by_contra no
    have u := Nat.mul_le_mul_right w (show C+1 ≤ 2*w by omega)
    rw [add_mul,one_mul] at u
    omega
  · intro h
    have u := Nat.mul_le_mul_right w h
    omega

theorem below (hw : 3 ≤ w) (h : C < 2*w) {f g : Quad w → ℤ}
    (hf : masks C (family w) 0 f) (hg : masks C (family w) 0 g) :
    area (family w 0) f g = 0 ∧
    ∀ σ τ, exchange (scan (family w 0) f σ) (scan (family w 0) g τ) = 0 := by
  have miss : ¬ Visible C (family w) 0 :=
    fun v => h.not_ge ((exact_cost hw C).mp ((at_height _ _
      (larger (unit_separator hw) (Nat.zero_le C))).mpr v))
  have a : pairing f (read (family w 0)) = 0 := Classical.byContradiction fun ne => miss ⟨f,hf,ne⟩
  have b : pairing g (read (family w 0)) = 0 := Classical.byContradiction fun ne => miss ⟨g,hg,ne⟩
  simp [integer,exchange_det,det,a,b]

theorem boundary (hw : 17 ≤ w) :
    (∀ i, Binary (family w i)) ∧ LinearIndependent ℚ (col (family w)) ∧
    Separates 0 (family w) ∧ Needed (family w) 0 ∧
    ¬ Oriented 33 (family w) 0 ∧ Oriented (2*w) (family w) 0 := by
  have h : 3 ≤ w := by omega
  have yes := (exact_cost h (2*w)).mpr le_rfl
  refine ⟨legal h,independent h,unit_separator h,needed _ _ (visible_of_area _ _ yes),
    fun low => ?_,yes⟩
  have := (exact_cost h 33).mp low
  omega

end PrimeOrb.Chain
end
#print axioms PrimeOrb.Chain.unit_separator
#print axioms PrimeOrb.Chain.independent
#print axioms PrimeOrb.Chain.exact_cost
#print axioms PrimeOrb.Chain.below
#print axioms PrimeOrb.Chain.boundary
