import CylinderAllocationBridge
import OrderedMassRectangle

namespace OrderedMass
open Finset
noncomputable section

def translatedPrefix (w : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  massPrefix w n + s

theorem translated_mono (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℝ) :
    Monotone (translatedPrefix w s) := by
  intro i j hij
  change massPrefix w i + s ≤ massPrefix w j + s
  linarith [prefix_mono w hw hij]

theorem translated_width (w : ℕ → ℝ) (s : ℝ) (p : ℕ) :
    translatedPrefix w s (p+1) - translatedPrefix w s p = w p := by
  unfold translatedPrefix
  rw [prefix_succ]
  ring

theorem row_translated_capacity (w v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (s : ℝ) (p N : ℕ) :
    (∑ q ∈ range N, mass (massPrefix w p) (massPrefix w (p+1))
      (translatedPrefix v s q) (translatedPrefix v s (q+1))) ≤ w p := by
  have h := block_mass (prefix_mono w hw (Nat.le_succ p))
    (translatedPrefix v s) (translated_mono v hv s) 0 N
  simp only [Nat.zero_add] at h
  rw [h]
  calc
    _ ≤ massPrefix w (p+1) - massPrefix w p :=
      mass_le_width (prefix_mono w hw (Nat.le_succ p))
        (translated_mono v hv s (Nat.zero_le N))
    _ = w p := by rw [prefix_succ]; ring

theorem col_translated_capacity (w v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (s : ℝ) (q N : ℕ) :
    (∑ p ∈ range N, mass (massPrefix w p) (massPrefix w (p+1))
      (translatedPrefix v s q) (translatedPrefix v s (q+1))) ≤ v q := by
  calc
    _ = ∑ p ∈ range N, mass (translatedPrefix v s q) (translatedPrefix v s (q+1))
        (massPrefix w p) (massPrefix w (p+1)) := sum_congr rfl fun _p _ => mass_comm _ _ _ _
    _ = mass (translatedPrefix v s q) (translatedPrefix v s (q+1))
        (massPrefix w 0) (massPrefix w N) := by
      simpa only [Nat.zero_add] using
        block_mass (translated_mono v hv s (Nat.le_succ q))
          (massPrefix w) (prefix_mono w hw) 0 N
    _ ≤ translatedPrefix v s (q+1) - translatedPrefix v s q :=
      mass_le_width (translated_mono v hv s (Nat.le_succ q))
        (prefix_mono w hw (Nat.zero_le N))
    _ = v q := translated_width v s q

theorem mass_translate_both (a b c d s : ℝ) :
    mass (a+s) (b+s) (c+s) (d+s) = mass a b c d := by
  unfold mass
  rw [min_add_add_right, max_add_add_right]
  ring_nf

end
end OrderedMass

namespace PrimeHorn.PrimePair
open OrderedMass Finset
noncomputable section

/-- A single fixed translation throughout a window preserves all capacities. -/
def shiftedAllocation (N : ℕ) (s : ℝ) : Allocation N where
  amount p q := mass (massPrefix positiveWeight p) (massPrefix positiveWeight (p+1))
    (translatedPrefix negativeWeight s q) (translatedPrefix negativeWeight s (q+1))
  nonneg _p _ _q _ := mass_nonneg _ _ _ _
  rows p _ := row_translated_capacity positiveWeight negativeWeight
    (fun _p => le_max_right _ _) (fun _p => le_max_right _ _) s p N
  cols q _ := col_translated_capacity positiveWeight negativeWeight
    (fun _p => le_max_right _ _) (fun _p => le_max_right _ _) s q N

/-- Align the two prefixes at an actual starting index, as in window-local data. -/
def windowShift (lo : ℕ) : ℝ :=
  massPrefix positiveWeight lo - massPrefix negativeWeight lo

theorem window_shift_aligns (lo : ℕ) :
    translatedPrefix negativeWeight (windowShift lo) lo = massPrefix positiveWeight lo := by
  unfold translatedPrefix windowShift
  ring

theorem shifted_rank_bound (P : PlaceChoices) (s : ℝ) {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    AllRanks.area P a b ≤ min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (shiftedAllocation N s) a b := by
  linarith [area_add_overlap_le (shiftedAllocation N s) P ha hab hN]

end
end PrimeHorn.PrimePair
#print axioms OrderedMass.translated_mono
#print axioms OrderedMass.translated_width
#print axioms OrderedMass.row_translated_capacity
#print axioms OrderedMass.col_translated_capacity
#print axioms OrderedMass.mass_translate_both
#print axioms PrimeHorn.PrimePair.shiftedAllocation
#print axioms PrimeHorn.PrimePair.window_shift_aligns
#print axioms PrimeHorn.PrimePair.shifted_rank_bound
