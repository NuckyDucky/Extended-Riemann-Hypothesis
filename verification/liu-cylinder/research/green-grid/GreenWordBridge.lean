import GreenWordCore
import GreenWordPaint

/-! Compare the price and the signed response using one set of sampled
quaternion words. The sampling rule may vary from cell to cell. -/
noncomputable section
namespace GreenWordBridge
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWindowTensor GreenPreviousSigns GreenSparseRead GreenWordBudget
open GreenWordPaint (time letter)
open GreenSampleDrift (sample)

variable (P : PlaceChoices)

theorem mixed_iff (Q k : ℕ) : GreenWordCore.mixed P Q k ↔
    ∃ i : Fin (Q+1), letter P Q k i ≠ letter P Q k (Fin.last Q) := by
  rw [GreenWordPaint.last]
  constructor
  · rintro ⟨j,hj,hne⟩
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    let i : Fin (Q+1) := ⟨Q-(k+1-j),by omega⟩
    have he : time Q k i = j := by dsimp [time,i]; omega
    refine ⟨i,?_⟩
    rwa [letter,he]
  · rintro ⟨i,hi⟩
    refine ⟨time Q k i,?_,hi⟩
    unfold time
    exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem joint (g : ℕ → ℕ) (hg : ∀ k, g k ≤ k) (Q : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : ∀ k ∈ s u v, k+1-g k ≤ Q) :
    wrong u v (sample P g) ≤ fee Q u ∧
    |area P u v - price g u v| ≤ fee Q u ∧
    0 ≤ fit u v - R u v (sample P g) ∧
    fit u v - R u v (sample P g) ≤ 4 * fee Q u := by
  have he := sampled P g hg Q hu hv hc
  have hf := (wrong_le P g u v).trans he
  rw [← exact_price]
  exact ⟨hf,(GreenSparseCylinder.compare P g hu hv).trans he,
    sub_nonneg.mpr ((le_abs_self _).trans (GreenSignEnvelope.envelope _ _ _)),
    (le_abs_self _).trans ((GreenSignEnvelope.error_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num)))⟩

/- Two sample times inside the same word share its variation budget. -/
include P in
theorem distance {Q k i j : ℕ} (hi : i ∈ GreenWordCore.span Q k)
    (hj : j ∈ GreenWordCore.span Q k) :
    |Y i - Y j| ≤ travelCost Q k := by
  suffices aux : ∀ a ∈ GreenWordCore.span Q k, ∀ b ∈ GreenWordCore.span Q k, a ≤ b → |Y b - Y a| ≤ travelCost Q k by
    rcases le_total i j with h|h
    · rw [abs_sub_comm]
      exact aux i hi j hj h
    · exact aux j hj i hi h
  intro a ha b hb hab
  have he := travel P hab
  rw [decode,decode] at he
  change Y b = Y a + ∑ l ∈ Ico a b, increment l at he
  rw [he,add_sub_cancel_left,travelCost]
  refine (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  intro l hl
  exact mem_Ico.mpr ⟨(mem_Icc.mp ha).1.trans (mem_Ico.mp hl).1,
    (mem_Ico.mp hl).2.trans_le (mem_Icc.mp hb).2⟩

include P in
theorem switch_price (g d : ℕ → ℕ) (Q : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hc : ∀ k ∈ s u v, g k ∈ GreenWordCore.span Q k ∧ d k ∈ GreenWordCore.span Q k) :
    |price g u v - price d u v| ≤ fee Q u := by
  rw [← exact_price,← exact_price,GreenSparseCylinder.bill,GreenSparseCylinder.bill,
    GreenJoin.cost_eq_join, GreenJoin.cost_eq_join]
  refine le_trans ?_ (integrated P Q hu hv)
  apply joinCost_abs_sub_le_of_block_errors (s u v)
    (fun k => h u v k * Y (g k)) (fun k => h u v k * Y (d k))
  intro k hk
  rw [← mul_sub,abs_mul,abs_of_nonneg (h_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (distance P (hc k hk).1 (hc k hk).2) (h_nonneg _ _ _)

#print axioms mixed_iff
#print axioms joint
#print axioms distance
#print axioms switch_price
end GreenWordBridge
