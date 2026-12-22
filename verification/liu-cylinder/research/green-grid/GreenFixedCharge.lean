import GreenFixedBudget
import GreenFixedMany
import GreenFixedSuffix

/-! Price of changing the endpoint across an entire history.
All shifts use the same clipped widths. -/
noncomputable section
namespace GreenFixedCharge
open FieldTarget Finset Real GreenFixedMotion GreenFixedRun GreenFixedMany
open GreenFixedBudget GreenWaveCell GreenFixedPaint GreenFieldEnergy GreenWordWeight
open GreenFixedSuffix
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def stop (δ u : ℝ) := (1+δ/2)*(u+1)
def top (δ u : ℝ) := ⌈exp (stop δ u)⌉₊
def weights (δ u : ℝ) := h (u+1) (stop δ u)
def Bad (κ δ u : ℝ) :=
  exp (κ*(u+1)) < pos (centeredSplitPrimeCellScore L) (u+1) (stop δ u)

theorem width_total (δ u : ℝ) :
    ∑ i ∈ s (u+1) (stop δ u), weights δ u i ≤ 2*exp (-(u+1)/2) := by
  simp only [weights,GreenFixedCylinder.width,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (GreenFixedCylinder.total _ _)

theorem small_sum (κ : ℝ) (hd : 0 < δ) (hu : 0 ≤ u) :
    (∑ i ∈ ends L κ δ u, weights δ u i *
        (variation L (steps L κ u) i + 2*(steps L κ u:ℝ))) ≤ exp (κ*u)/8 := by
  let Q := steps L κ u
  let S := s (u+1) (stop δ u)
  have hr := rate_pos L
  have hQ : (Q:ℝ) * (100*(rate L+1)) ≤ exp ((1/2+κ)*u) :=
    (le_div_iff₀ (by positivity : (0:ℝ)<100*(rate L+1))).mp (Nat.floor_le (by positivity))
  have hw : ∑ i ∈ S, weights δ u i ≤ 2*exp (-(u+1)/2) := width_total _ _
  have hc : (∑ i ∈ S, weights δ u i * variation L Q i) ≤ charge L Q (u+1) :=
    integrated L Q (by linarith) (by unfold stop; nlinarith)
  have h₁ : charge L Q (u+1) * exp (u/2) ≤ 3 * rate L * Q := by
    have hh := GreenWordInterior.root_lower hu
    have hp := (exp_pos _).trans_le hh
    unfold charge
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3 * rate L * Q / GreenWordWeight.root ⌊exp (u+1)⌋₊)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  have h₂ : (∑ i ∈ S, weights δ u i) * exp (u/2) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have h₃ : (∑ i ∈ S, weights δ u i * (variation L Q i + 2*(Q:ℝ))) ≤ exp (κ*u)/8 := by
    simp only [mul_add,sum_add_distrib,← sum_mul]
    apply le_of_mul_le_mul_right _ (exp_pos (u/2))
    rw [div_mul_eq_mul_div,← exp_add,show κ*u+u/2 = (1/2+κ)*u by ring]
    have h₄ := (mul_le_mul_of_nonneg_right hc (exp_pos (u/2)).le).trans h₁
    have h₅ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) Q)
    nlinarith only [hQ,h₄,h₅,Nat.cast_nonneg (α := ℝ) Q,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) Q)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) h₃
  intro i _ _
  exact mul_nonneg (h_nonneg _ _ _) (add_nonneg (vpos _ _ _) (by positivity))

theorem every_clock (hk : 0 < κ) (hd : 0 < δ) (hu : 0 ≤ u) (hp : Bad L κ δ u)
    (g : ℕ → ℕ) (hg : linked (steps L κ u) g (u+1) (stop δ u)) :
    exp (κ*u)/2 < reading (centeredSplitPrimeCellScore L) (u+1) (stop δ u) g ∧
    ∀ (t : GreenMeanTree.Tree), Builds (block (centeredSplitPrimeCellScore L) (u+1) (stop δ u) g)
      ((s (u+1) (stop δ u)).image g) t → ∀ n : ℕ,
      let z := GreenFixedPaint.root (centeredSplitPrimeCellScore L) (u+1) (stop δ u) n
      exp (κ*u)/2 < max z 0 + GreenMeanTree.read (GreenMeanTree.store t) z := by
  have hb := GreenFixedBudget.bound L (by linarith : 0 ≤ u+1) (by unfold stop; nlinarith) hg
  have he : exp (κ*u) ≤ exp (κ*(u+1)) := exp_le_exp.mpr (by linarith)
  unfold Bad at hp
  have hh : exp (κ*u)/2 < reading (centeredSplitPrimeCellScore L) (u+1) (stop δ u) g := by
    linarith only [he,hp,hb,fee L (κ := κ) hu]
  refine ⟨hh,fun t ht n => ?_⟩
  dsimp only
  rw [← (recovered _ _ _ _ n ht).2]
  exact hh.trans_le (band _ _ _ _).1

theorem initial {i k N : ℕ} (hi : N ≤ i) (hk : k < N/2+1) :
    deficit L i k = deficit L i 0 := by
  unfold deficit
  congr 1
  ext n
  simp only [mem_filter,DyadicPrimeWindow.cellIndices,mem_range]
  omega

#print axioms width_total
#print axioms small_sum
#print axioms every_clock
#print axioms initial
end GreenFixedCharge
