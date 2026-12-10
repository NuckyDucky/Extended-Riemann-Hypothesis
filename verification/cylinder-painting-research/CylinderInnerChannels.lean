import CylinderCornerLocal
import CylinderCommutatorProbe
import Mathlib.Tactic

/-! Chronological corner contrasts of the original finite arithmetic.
The two independent differences retain the information killed by the
three-corner average. In particular, the j contrast is exactly a swap-only
sum: equal corner contributions at fixed points and three-cycles cancel. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion BigOperators
open Finset
noncomputable section

def IsSlotOrder (l : List (Fin 3)) : Prop :=
  l = [0,1,2] ∨ l = [0,2,1] ∨ l = [1,0,2] ∨
  l = [1,2,0] ∨ l = [2,0,1] ∨ l = [2,1,0]

private theorem order_step (g : Move) {l : List (Fin 3)} (h : IsSlotOrder l) :
    IsSlotOrder (l.map g.mapSlot) := by
  unfold IsSlotOrder at h ⊢
  rcases h with h|h|h|h|h|h <;> subst l <;> cases g <;> decide +kernel

private theorem fold_order (ps : List ℕ) (l : List (Fin 3)) (h : IsSlotOrder l) :
    IsSlotOrder (ps.foldl (fun slots p => slots.map (cubicMove p).mapSlot) l) := by
  induction ps generalizing l with
  | nil => exact h
  | cons p ps ih => exact ih _ (order_step (cubicMove p) h)

theorem slotsBefore_order (p : ℕ) : IsSlotOrder (slotsBefore p) :=
  fold_order _ _ (Or.inl rfl)

private theorem recombine_order (g : Move) (l : List (Fin 3)) (h : IsSlotOrder l) :
    cornerInteraction g (l[0]?.getD 0) +
      cornerInteraction g (l[1]?.getD 0) +
      cornerInteraction g (l[2]?.getD 0) = interaction g := by
  rcases h with h|h|h|h|h|h <;> subst l <;> cases g <;> decide +kernel

theorem chronological_recombine (p : ℕ) :
    chronologicalCorner p 0 + chronologicalCorner p 1 +
      chronologicalCorner p 2 = interaction (cubicMove p) :=
  recombine_order _ _ (slotsBefore_order p)

def swapSlotSign (t : Fin 3) : ℤ := ![0,1,-1] t

theorem corner_j_difference (g : Move) (a b : Fin 3) :
    (cornerInteraction g a).imJ - (cornerInteraction g b).imJ =
      if g = .swap then swapSlotSign a - swapSlotSign b else 0 := by
  cases g <;> fin_cases a <;> fin_cases b <;> decide +kernel

theorem corner_normal_line (g : Move) (t : Fin 3) :
    (cornerInteraction g t).imI = (cornerInteraction g t).imJ ∧
      (cornerInteraction g t).imK = -(cornerInteraction g t).imJ := by
  cases g <;> fin_cases t <;> decide +kernel

def cornerJ (s : Finset ℕ) (weight : ℕ → ℝ) (label : Fin 3) : ℝ :=
  ∑ p ∈ s, weight p * ((chronologicalCorner p label).imJ : ℝ)

def cornerReal (s : Finset ℕ) (weight : ℕ → ℝ) (label : Fin 3) : ℝ :=
  ∑ p ∈ s, weight p * ((chronologicalCorner p label).re : ℝ)

theorem cornerJ_difference_swap_only (s : Finset ℕ) (weight : ℕ → ℝ)
    (a b : Fin 3) :
    cornerJ s weight a - cornerJ s weight b =
      ∑ p ∈ s, if cubicMove p = .swap then
        weight p * ((swapSlotSign ((slotsBefore p)[a.val]?.getD 0) -
          swapSlotSign ((slotsBefore p)[b.val]?.getD 0) : ℤ) : ℝ)
      else 0 := by
  unfold cornerJ
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_sub,← Int.cast_sub]
  simp only [chronologicalCorner,corner_j_difference]
  split_ifs <;> simp

theorem cornerJ_sum (s : Finset ℕ) (weight : ℕ → ℝ) :
    cornerJ s weight 0 + cornerJ s weight 1 + cornerJ s weight 2 =
      ∑ p ∈ s, weight p * ((interaction (cubicMove p)).imJ : ℝ) := by
  unfold cornerJ
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have h := congrArg (fun q : Quaternion ℤ => q.imJ) (chronological_recombine p)
  simp only [Quaternion.imJ_add] at h
  rw [← mul_add,← mul_add,← Int.cast_add,← Int.cast_add,h]

/-- The sum of the three scalar readings is the original signed box
coefficient, multiplied by three (the integral corner convention). -/
theorem cornerReal_sum (s : Finset ℕ) (weight : ℕ → ℝ) :
    cornerReal s weight 0 + cornerReal s weight 1 + cornerReal s weight 2 =
      3 * (∑ p ∈ s, weight p * ((cubicMove p).coefficient : ℝ)) := by
  unfold cornerReal
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h := congrArg (fun q : Quaternion ℤ => q.re) (chronological_recombine p)
  simp only [Quaternion.re_add] at h
  rw [← mul_add,← mul_add,← Int.cast_add,← Int.cast_add,h,interaction_scalar]
  push_cast
  ring

/-- The original complex slot and the two independent centered differences
give a reversible reading; the relation holds for any real triple. -/
theorem recover_from_total_differences (a b c : ℝ) :
    let m := a+b+c
    let d := a-b
    let e := a-c
    ((m+d+e)/3,(m-2*d+e)/3,(m+d-2*e)/3) = (a,b,c) := by
  dsimp only
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem triple_energy (a b c : ℝ) :
    3*(a^2+b^2+c^2) = (a+b+c)^2+(a-b)^2+(a-c)^2+(b-c)^2 := by
  ring

def realMark (q : Quaternion ℤ) : ℍ[ℝ] :=
  ⟨q.re,q.imI,q.imJ,q.imK⟩

theorem cube_reads_corner (g : Move) (t : Fin 3) :
    let q := cornerInteraction g t
    CubicProbe.root * realMark q - realMark q * CubicProbe.root =
      ⟨0,0,-(q.imJ : ℝ),-(q.imJ : ℝ)⟩ := by
  dsimp only [realMark]
  rw [cube_commutator,(corner_normal_line g t).2,Int.cast_neg]

/-- Both painted components of the local corner are completely retained. -/
theorem square_reads_corner (g : Move) (t : Fin 3) :
    let q := cornerInteraction g t
    SquareProbe.root * realMark q - realMark q * SquareProbe.root =
      ⟨0,0,-Real.sqrt 2*(q.imJ : ℝ),-(Real.sqrt 2*(q.imJ : ℝ))⟩ := by
  dsimp only [realMark]
  rw [square_commutator,(corner_normal_line g t).2,Int.cast_neg]
  apply Quaternion.ext <;> simp <;> ring

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.slotsBefore_order
#print axioms PrimeHorn.InnerPaint.chronological_recombine
#print axioms PrimeHorn.InnerPaint.corner_j_difference
#print axioms PrimeHorn.InnerPaint.corner_normal_line
#print axioms PrimeHorn.InnerPaint.cornerJ_difference_swap_only
#print axioms PrimeHorn.InnerPaint.cornerJ_sum
#print axioms PrimeHorn.InnerPaint.cornerReal_sum
#print axioms PrimeHorn.InnerPaint.recover_from_total_differences
#print axioms PrimeHorn.InnerPaint.triple_energy
#print axioms PrimeHorn.InnerPaint.cube_reads_corner
#print axioms PrimeHorn.InnerPaint.square_reads_corner
