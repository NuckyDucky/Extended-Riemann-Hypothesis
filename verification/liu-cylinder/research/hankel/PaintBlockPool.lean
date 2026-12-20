import PaintBlockFit

/-!
Pooling different parts of a block. The two slopes may be chosen
independently. Positive mass on their overlap bounds the change in slope.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Finset
variable {ι : Type} [DecidableEq ι] (w x y : ι → ℝ)

omit [DecidableEq ι] in
theorem loss_nonneg (hw : ∀ i, 0 ≤ w i) (S : Finset ι) (b : ℝ) :
    0 ≤ loss S w x y b :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

omit [DecidableEq ι] in
theorem loss_mono (hw : ∀ i, 0 ≤ w i) {S T : Finset ι} (h : S ⊆ T) (b : ℝ) :
    loss S w x y b ≤ loss T w x y b :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

theorem union_loss (S T : Finset ι) (b : ℝ) :
    loss (S ∪ T) w x y b + loss (S ∩ T) w x y b =
    loss S w x y b + loss T w x y b :=
  by unfold loss; exact sum_union_inter

omit [DecidableEq ι] in
theorem min_loss {S : Finset ι} (hp : 0 < xx S w x) (b : ℝ) :
    variance S w x y ≤ loss S w x y b := by
  rw [completing_square S w x y hp]
  exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

omit [DecidableEq ι] in
theorem loss_at_best {S : Finset ι} (hp : 0 < xx S w x) :
    loss S w x y (best S w x y) = variance S w x y := by
  rw [completing_square S w x y hp,sub_self]
  ring

theorem overlap_slopes (hw : ∀ i, 0 ≤ w i) (S T : Finset ι) (a b : ℝ) :
    xx (S ∩ T) w x * (a-b)^2 ≤ 2*(loss S w x y a + loss T w x y b) := by
  calc
    _ ≤ 2*(loss (S ∩ T) w x y a + loss (S ∩ T) w x y b) := by
      unfold loss xx err
      rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_nonneg (hw i) (sq_nonneg (2*y i - (a+b)*x i))
      linarith only [h]
    _ ≤ _ := by
      gcongr
      · exact loss_mono w x y hw inter_subset_left a
      · exact loss_mono w x y hw inter_subset_right b

/-- A sufficient bound for a union. Put the smaller mass second. -/
theorem pool (hw : ∀ i, 0 ≤ w i) (S T : Finset ι)
    (hs : 0 < xx S w x) (ht : 0 < xx T w x) (hu : 0 < xx (S ∪ T) w x)
    (hi : 0 < xx (S ∩ T) w x) :
    variance (S ∪ T) w x y ≤
      (1 + 2*xx T w x / xx (S ∩ T) w x) * (variance S w x y + variance T w x y) := by
  let a := best S w x y
  let b := best T w x y
  have h₁ : loss S w x y a = variance S w x y := loss_at_best w x y hs
  have h₂ : loss T w x y b = variance T w x y := loss_at_best w x y ht
  have h₃ := overlap_slopes w x y hw S T a b
  rw [h₁,h₂] at h₃
  have h₄ : (a-b)^2 ≤ (2*(variance S w x y + variance T w x y)) / xx (S ∩ T) w x :=
    (le_div_iff₀ hi).mpr (by rwa [mul_comm])
  have h₅ := mul_le_mul_of_nonneg_left h₄ ht.le
  have hu' := union_loss w x y S T a
  rw [h₁,completing_square T w x y ht] at hu'
  have hn := loss_nonneg w x y hw (S ∩ T) a
  apply (min_loss w x y hu a).trans
  calc
    _ ≤ variance S w x y + variance T w x y + xx T w x * (a-b)^2 := by
      dsimp [b]
      linarith only [hu', hn]
    _ ≤ _ := by
      apply (add_le_add_right h₅ (variance S w x y + variance T w x y)).trans_eq
      ring

#print axioms overlap_slopes
#print axioms pool
end FieldTarget.Spire.Block
