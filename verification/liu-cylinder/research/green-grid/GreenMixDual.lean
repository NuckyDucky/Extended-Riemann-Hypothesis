import Mathlib

/-! Finite linear minimax. Only coordinates on the given finite sets enter the payoff. -/
namespace GreenMixDual
open Finset
variable {ι : Type*} (I : Finset ℕ) (J : Finset ι) (h : ℕ → ℝ) (x : ι → ℕ → ℝ)

private def payoff (l : ι → ℝ) (t : ℕ → ℝ) :=
  ∑ i ∈ I, t i * ∑ j ∈ J, l j * x j i

private theorem swap (l : ι → ℝ) (t : ℕ → ℝ) :
    payoff I J x l t = ∑ j ∈ J, l j * ∑ i ∈ I, t i * x j i := by
  simp only [payoff,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

set_option maxHeartbeats 600000 in
private theorem saddle (hj : J.Nonempty) :
    ∃ l : ι → ℝ, (∀ j ∈ J, 0 ≤ l j) ∧ (∑ j ∈ J, l j) = 1 ∧
      ∃ t ∈ Set.Icc (0 : ℕ → ℝ) (fun i => max (h i) 0),
        ∀ j ∈ J, ∀ y ∈ Set.Icc (0 : ℕ → ℝ) (fun i => max (h i) 0),
          payoff I J x l y ≤ ∑ i ∈ I, t i * x j i := by
  classical
  let X := Set.Icc (0 : ι → ℝ) 1 ∩ {l | ∑ j ∈ J, l j = (1:ℝ)}
  let Y := Set.Icc (0 : ℕ → ℝ) (fun i => max (h i) 0)
  have vertex (j : ι) (hj : j ∈ J) : (fun k => if k = j then (1:ℝ) else 0) ∈ X := by
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · by_cases he : i = j <;> simp [he]
    · by_cases he : i = j <;> simp [he]
    · simp [hj]
  obtain ⟨j,hj⟩ := hj
  have cx : Convex ℝ X := by
    apply (convex_Icc _ _).inter
    intro l hl m hm a b _ _ hab
    change ∑ j ∈ J, l j = 1 at hl
    change ∑ j ∈ J, m j = 1 at hm
    change ∑ j ∈ J, (a • l + b • m) j = 1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hl,hm,mul_one,hab]
  have kx : IsCompact X := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop : Continuous (fun l : ι → ℝ => ∑ j ∈ J, l j)) continuous_const)
  have cy : Convex ℝ Y := convex_Icc _ _
  have ny : Y.Nonempty := ⟨0,le_rfl,fun i => le_max_right _ _⟩
  have left (y : ℕ → ℝ) : ConvexOn ℝ X (fun l => payoff I J x l y) := by
    refine ⟨cx,fun l _ m _ a b _ _ _ => le_of_eq ?_⟩
    simp only [swap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  have right (l : ι → ℝ) : ConcaveOn ℝ Y (payoff I J x l) := by
    refine ⟨cy,fun y _ z _ a b _ _ _ => le_of_eq ?_⟩
    simp only [payoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  have lc (y : ℕ → ℝ) : Continuous (fun l => payoff I J x l y) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const)
  have rc (l : ι → ℝ) : Continuous (payoff I J x l) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  obtain ⟨l,hl,t,ht,hs⟩ := Sion.exists_isSaddlePointOn (f := payoff I J x)
    ⟨_,vertex j hj⟩ cx kx
    (fun y _ => (lc y).continuousOn.lowerSemicontinuousOn)
    (fun y _ => (left y).quasiconvexOn) cy ny isCompact_Icc
    (fun l _ => (rc l).continuousOn.upperSemicontinuousOn)
    (fun l _ => (right l).quasiconcaveOn)
  refine ⟨l,fun k _ => hl.1.1 k,hl.2,t,ht,fun k hk y hy => ?_⟩
  have hw := hs _ (vertex k hk) y hy
  rw [swap I J x (fun i => if i = k then 1 else 0)] at hw
  simpa [ite_mul,hk] using hw

theorem dual (B : ℝ) (hj : J.Nonempty) (hh : ∀ i ∈ I, 0 ≤ h i) :
    (∃ l : ι → ℝ, (∀ j ∈ J, 0 ≤ l j) ∧ (∑ j ∈ J, l j) = 1 ∧
      (∑ i ∈ I, h i * max (∑ j ∈ J, l j * x j i) 0) ≤ B) ↔
    (∀ t : ℕ → ℝ, (∀ i ∈ I, 0 ≤ t i ∧ t i ≤ h i) →
      ∃ j ∈ J, (∑ i ∈ I, t i * x j i) ≤ B) := by
  classical
  constructor
  · rintro ⟨l,hl,hs,hb⟩ t ht
    have hp : payoff I J x l t ≤ B := by
      refine le_trans (sum_le_sum ?_) hb
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ht i hi).1 |>.trans
        (mul_le_mul_of_nonneg_right (ht i hi).2 (le_max_right _ _))
    rw [swap] at hp
    by_contra! hbad
    obtain ⟨k,hk,hpos⟩ := (sum_pos_iff_of_nonneg hl).mp (by rw [hs]; norm_num)
    have hlt : (∑ j ∈ J, l j * B) < ∑ j ∈ J, l j * ∑ i ∈ I, t i * x j i :=
      sum_lt_sum (fun j h => mul_le_mul_of_nonneg_left (hbad j h).le (hl j h))
        ⟨k,hk,mul_lt_mul_of_pos_left (hbad k hk) hpos⟩
    rw [← sum_mul,hs,one_mul] at hlt
    exact hlt.not_ge hp
  · intro bound
    obtain ⟨l,hl,hs,t,ht,win⟩ := saddle I J h x hj
    obtain ⟨j,hj',hb⟩ := bound t (fun i hi =>
      ⟨ht.1 i,(ht.2 i).trans_eq (max_eq_left (hh i hi))⟩)
    let y (i : ℕ) := if 0 ≤ ∑ k ∈ J, l k * x k i then max (h i) 0 else 0
    have hy : y ∈ Set.Icc (0 : ℕ → ℝ) (fun i => max (h i) 0) := by
      constructor <;> intro i <;> unfold y <;> split <;> simp
    refine ⟨l,hl,hs,le_trans (le_of_eq ?_) ((win j hj' y hy).trans hb)⟩
    refine sum_congr rfl fun i hi => ?_
    unfold y
    rw [max_eq_left (hh i hi)]
    split
    · rename_i h0
      rw [max_eq_left h0]
    · rename_i h0
      rw [max_eq_right (not_le.mp h0).le,mul_zero,zero_mul]

#print axioms dual
end GreenMixDual
