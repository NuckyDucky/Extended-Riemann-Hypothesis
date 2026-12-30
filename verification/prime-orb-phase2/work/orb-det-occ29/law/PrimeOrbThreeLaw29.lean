import PrimeOrbThreeExtra29

/-! # Integer direction and quantitative rank loss for three extra columns

Choose the pivot by its width. A failed height 33 separation gives one
integer before choosing the embedding and the left marking. The rank loss
and the lower bound on the pivot rank use the same cylinder.
-/
noncomputable section
namespace PrimeOrb.ThreeExtra
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Rectangle PrimeOrb.Pencil
open scoped Classical
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {w k i : ℕ}

theorem bill_estimate (t : Fin (w+3) → Term w) (full : Full t)
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i) :
    0 < bill t p (2*i-w) ∧
      4*bill t p (2*i-w) ≤ 51*w*2^(w+(2*i-w)) := by
  let k := 2*i-w
  have hk : k+(w-i) = i := by unfold k; omega
  have eq : 4^k*(4:ℕ)^(w-i) = 4^i := by rw [← pow_add,hk]
  have high (j : ℕ) (hj : i < j) (u : j ≤ w) : 4^k*(4:ℕ)^(w-j) ≤ 4^j := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have mass := split_cost (w := w) (T := 4^k) (i := i) (by omega) eq.ge high
    (Nat.pow_le_pow_right (by decide) (by omega))
  have pivot : cost w (4^k) (shape w p) = 4^i := by simp [cost,atp,eq]
  have row (j : Fin (w+3)) : Rectangle.rows (t j) k = cost w (4^k) (shape w j) := by
    simp only [Rectangle.rows,cost,(full j).1,(full j).2,pow_mul,pow_add]
    rw [mul_comm ((2^2)^(w-shape w j))]
    rfl
  have a : 16*(4:ℕ)^k ≤ 4^i := by
    rw [show 16=4^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 16 ≤ (4:ℕ)^i := Nat.pow_le_pow_right (by decide : 0 < 4) hi
  rw [Fin.sum_univ_succAbove _ p,pivot,eq,pow_succ] at mass
  have area : (2:ℕ)^(w+k) = 4^i := by rw [show w+k=2*i by omega,pow_mul]; rfl
  unfold bill
  let S := ∑ j, cost w (4^k) (shape w (p.succAbove j))
  have hs : 0 < S ∧ 4*S ≤ 3*(4:ℕ)^i := by unfold S; omega
  change 0 < (14*w+(2*w+k))*(∑ j, rows (t (p.succAbove j)) k) ∧
    4*((14*w+(2*w+k))*(∑ j, rows (t (p.succAbove j)) k)) ≤ 51*w*2^(w+k)
  simp only [row,area]
  refine ⟨Nat.mul_pos (by omega) hs.1,?_⟩
  calc
    _ = (14*w+(2*w+k))*(4*S) := by unfold S; ring
    _ ≤ 17*w*(3*4^i) := Nat.mul_le_mul (by omega) hs.2
    _ = _ := by ring

private theorem add_rank {I : Type} [Fintype I] (A B : Matrix I I ℚ) :
    (A+B).rank ≤ A.rank+B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,
    (congrArg (fun u : (I → ℚ) →ₗ[ℚ] (I → ℚ) => u x) (Matrix.mulVecLin_add A B)).symm⟩

theorem rank_sum (z : Term w) {e : Label k → Label w} (he : Function.Injective e)
    {n : ℤ} (hn : n ≠ 0) :
    2^(w+k) ≤ (pencil z e 1 0).rank + (pencil z e 1 (-n)).rank := by
  have eq : pencil z e 1 0 + (-1 : ℚ) • pencil z e 1 (-n) =
      (n : ℚ) • (1 : Matrix (Rect w k) (Rect w k) ℚ) := by
    ext x y
    simp [pencil,Matrix.one_apply,target,← Prod.ext_iff,(includeRow_inj he).eq_iff]
    split_ifs <;> ring
  have h := add_rank (pencil z e 1 0) ((-1 : ℚ) • pencil z e 1 (-n))
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),
    Matrix.rank_one,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (show (-1 : ℚ) ≠ 0 by norm_num))] at h
  simpa only [Rect,Fintype.card_prod,Label,Fintype.card_fin,pow_add] using h

def LeftMark (t : Fin (w+3) → Term w) (p : Fin (w+3)) (n : ℤ)
    (e : Label k → Label w) : Prop :=
  ∃ F : Rect w k → ℤ, (∃ i, F i ≠ 0) ∧ (∀ i, |F i| ≤ 2^(14*w)) ∧
    (∀ j, j ≠ p → ∀ q, ∑ i, F i * Pencil.restrict (t j) e i q = 0) ∧
    (∀ q, ∑ i, F i * Pencil.restrict (t p) e i q = n * F q)

structure FailureAt (t : Fin (w+3) → Term w) (p : Fin (w+3)) (n : ℤ)
    (e : Label k → Label w) : Prop where
  mark : LeftMark t p n e
  deficit : (14*w)*(pencil (t p) e 1 (-n)).rank < bill t p k
  upper : 56*(pencil (t p) e 1 (-n)).rank < 51*2^(w+k)
  lower : 5*2^(w+k) < 56*(pencil (t p) e 1 0).rank

theorem common (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i) (bad : ¬ Separates 33 t) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ 2^(3*w+(2*i-w)) ∧ Law t p n ∧
      ¬ Available t p 1 (-n) ∧
      ∀ e : Label (2*i-w) → Label w, Function.Injective e → FailureAt t p n e := by
  have hw : 0 < w := by omega
  have pay := funded t full hi ih mid p atp
  have lk : 2^(2*i-w) ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by omega)
  have inj : Function.Injective (Fin.castLE lk) := by
    intro x y h
    exact Fin.ext (congrArg (fun z : Label w => z.val) h)
  obtain ⟨n,nz,size,law,fail⟩ := Pencil.obstruction hw t ht p inj pay bad
  refine ⟨n,nz,size,law,fail,fun e he => ?_⟩
  obtain ⟨pos,price⟩ := bill_estimate t full hi ih mid p atp
  have d : (14*w)*(pencil (t p) e 1 (-n)).rank < bill t p (2*i-w) := by
    by_contra h
    have le := le_of_not_gt h
    have rpos : 0 < (pencil (t p) e 1 (-n)).rank := by
      by_contra no
      rw [show (pencil (t p) e 1 (-n)).rank = 0 by omega,mul_zero] at le
      omega
    exact fail ⟨_,e,he,rpos,le⟩
  have h : 56*(pencil (t p) e 1 (-n)).rank < 51*2^(w+(2*i-w)) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le w)
    linarith only [d,price]
  exact ⟨everywhere hw t ht p law he pay,d,h,by have := rank_sum (t p) he nz; omega⟩

theorem low_rank (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i)
    {e : Label (2*i-w) → Label w} (he : Function.Injective e)
    (small : 56*(pencil (t p) e 1 0).rank ≤ 5*2^(w+(2*i-w))) :
    Separates 33 t := by
  by_contra bad
  obtain ⟨_,_,_,_,_,all⟩ := common t full ht hi ih mid p atp bad
  exact (all e he).lower.not_ge small

theorem low_global_rank (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i)
    (small : 56*(pencil (t p) (id : Label w → Label w) 1 0).rank ≤ 5*4^i) :
    Separates 33 t := by
  have lk : 2^(2*i-w) ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by omega)
  let e : Label (2*i-w) → Label w := Fin.castLE lk
  have inj : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun z : Label w => z.val) h)
  apply low_rank t full ht hi ih mid p atp inj
  rw [Nat.add_sub_of_le mid,pow_mul]
  exact (Nat.mul_le_mul_left 56 (Matrix.rank_submatrix_le
    (pencil (t p) (id : Label w → Label w) 1 0) (includeRow e) (includeRow e))).trans small

/-- With any ordering that makes the nonzero off-diagonal entries
strictly ascending, a left eigenvector exposes a diagonal entry. -/
theorem on_diagonal {t : Fin (w+3) → Term w} {p : Fin (w+3)} {n : ℤ}
    {e : Label k → Label w} (mark : LeftMark t p n e)
    (h : Rect w k → ℕ)
    (triangular : ∀ x y, x ≠ y → Pencil.restrict (t p) e x y ≠ 0 → h x < h y) :
    ∃ x, Pencil.restrict (t p) e x x = n := by
  obtain ⟨F,⟨x,hx⟩,_,_,eig⟩ := mark
  let S := univ.filter (fun y => F y ≠ 0)
  have nonempty : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨y,hy,least⟩ := exists_min_image S h nonempty
  have ny := (mem_filter.mp hy).2
  have d := eig y
  rw [sum_eq_single_of_mem y (mem_univ _)] at d
  · rw [mul_comm n] at d
    exact ⟨y,mul_left_cancel₀ ny d⟩
  · intro z _ ne
    by_cases hz : F z = 0
    · rw [hz,zero_mul]
    have le := least z (mem_filter.mpr ⟨mem_univ _,hz⟩)
    have eq : Pencil.restrict (t p) e z y = 0 := by
      by_contra no
      exact le.not_gt (triangular z y ne no)
    rw [eq,mul_zero]

/-- Two affordable restrictions with disjoint nonzero diagonal values suffice. -/
theorem disjoint_diagonals (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i)
    {e f : Label (2*i-w) → Label w} (he : Function.Injective e) (hf : Function.Injective f)
    (a b : Rect w (2*i-w) → ℕ)
    (u : ∀ x y, x ≠ y → Pencil.restrict (t p) e x y ≠ 0 → a x < a y)
    (v : ∀ x y, x ≠ y → Pencil.restrict (t p) f x y ≠ 0 → b x < b y)
    (sep : ∀ x y, Pencil.restrict (t p) e x x = Pencil.restrict (t p) f y y →
      Pencil.restrict (t p) e x x = 0) :
    Separates 33 t := by
  by_contra bad
  obtain ⟨n,nz,_,_,_,all⟩ := common t full ht hi ih mid p atp bad
  obtain ⟨x,hx⟩ := on_diagonal (all e he).mark a u
  obtain ⟨y,hy⟩ := on_diagonal (all f hf).mark b v
  exact nz (hx.symm.trans (sep x y (hx.trans hy.symm)))

/-- A small number of first-face slices limits every restricted matrix rank. -/
theorem slice_rank (z : Term w) (e : Label k → Label w) :
    (pencil z e 1 0).rank ≤ (Set.range z.t₁).ncard * 2^k := by
  let X := Set.range z.t₁
  let _ : Fintype X := (Set.finite_range z.t₁).fintype
  let rep : X → Label w := fun x => x.property.choose
  let idx : Label w → X := fun a => ⟨z.t₁ a,a,rfl⟩
  have change_row (a : Label w) : z.t₁ (rep (idx a)) = z.t₁ a :=
    (idx a).property.choose_spec
  let M := pencil z e 1 0
  let A : Matrix (X × Label k) (Rect w k) ℚ :=
    Matrix.of fun x y => M (rep x.1,x.2) y
  let proj : Rect w k → X × Label k := fun x => (idx x.1,x.2)
  have eq : M = A.submatrix proj id := by
    ext x y
    simp only [M,A,proj,pencil,Matrix.of_apply,Matrix.submatrix_apply,id_eq,zero_mul,add_zero,
      one_mul,CylinderTest.read,includeRow,Term.contract,change_row]
  change M.rank ≤ _
  rw [eq]
  refine (Matrix.rank_submatrix_le _ _ _).trans (A.rank_le_card_height.trans_eq ?_)
  rw [Fintype.card_prod,Set.fintypeCard_eq_ncard]
  simp [X,Label]

theorem few_slices (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i)
    (small : 56*(Set.range (t p).t₁).ncard ≤ 5*2^w) :
    Separates 33 t := by
  have lk : 2^(2*i-w) ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) (by omega)
  let e : Label (2*i-w) → Label w := Fin.castLE lk
  have inj : Function.Injective e :=
    fun _ _ h => Fin.ext (congrArg (fun z : Label w => z.val) h)
  apply low_rank t full ht hi ih mid p atp inj
  refine (Nat.mul_le_mul_left 56 (slice_rank (t p) e)).trans ?_
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ small

/-- Already one pivot whose first face ignores its input letter suffices.
No constraint beyond legality and the width profile is placed on other columns. -/
theorem constant_first (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j))
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i)
    (flat : ∀ a b, (t p).t₁ a = (t p).t₁ b) : Separates 33 t := by
  have one : (Set.range (t p).t₁).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.finite_range _)).mpr
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact flat a b
  have bound : 16 ≤ 2^w :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4 ≤ w)
  exact few_slices t full ht hi ih mid p atp (by omega)

end PrimeOrb.ThreeExtra
end
#print axioms PrimeOrb.ThreeExtra.bill_estimate
#print axioms PrimeOrb.ThreeExtra.rank_sum
#print axioms PrimeOrb.ThreeExtra.common
#print axioms PrimeOrb.ThreeExtra.low_rank
#print axioms PrimeOrb.ThreeExtra.low_global_rank
#print axioms PrimeOrb.ThreeExtra.disjoint_diagonals
#print axioms PrimeOrb.ThreeExtra.few_slices
#print axioms PrimeOrb.ThreeExtra.constant_first
