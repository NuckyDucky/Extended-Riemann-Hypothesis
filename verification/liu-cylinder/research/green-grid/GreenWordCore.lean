import GreenWordBudget
import GreenWordOrder

/-! For each word keep the least height sustained in one direction over
all of its letters. A word which returns after a turn is not constant. -/
noncomputable section
namespace GreenWordCore
open Finset PrimeHorn PrimeHorn.AllRanks GreenWaveCell GreenRankCarry
open GreenPreviousSigns GreenPrimeTest GreenWordBudget GreenSquareSampling
open GreenReverseBudget

def span (Q k : ℕ) := Icc (k+1-Q) (k+1)
theorem endpoint (Q k : ℕ) : k+1 ∈ span Q k := mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩

theorem exists_time (Q k : ℕ) : (span Q k).Nonempty := ⟨k+1,endpoint Q k⟩

def floorHeight (d : ℝ) (Q k : ℕ) :=
  (span Q k).inf' (exists_time Q k) (fun j => d * Y j)
def kept (d : ℝ) (Q k : ℕ) := max (floorHeight d Q k) 0
def core (d : ℝ) (Q : ℕ) (u v : ℝ) := ∑ k ∈ s u v, h u v k * kept d Q k
def price (Q : ℕ) (u v : ℝ) := min (core 1 Q u v) (core (-1) Q u v)
def allArea (d u v : ℝ) := ∑ k ∈ s u v, h u v k * max (d * X k) 0

variable (P : PlaceChoices) (Q : ℕ) {u v : ℝ}

def mixed (k : ℕ) : Prop := ∃ j ∈ span Q k, label (paint P) j ≠ orient k

theorem height_iff (d : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t < kept d Q k ↔ ∀ j ∈ span Q k, t < d * Y j := by
  rw [kept,lt_max_iff,or_iff_left (not_lt.mpr ht),floorHeight,Finset.lt_inf'_iff]

theorem upper (d : ℝ) (k : ℕ) : kept d Q k ≤ max (d * X k) 0 := by
  have hmin : floorHeight d Q k ≤ d * Y (k+1) := by
    have hr : floorHeight d Q k ≤ floorHeight d Q k := le_rfl
    rw [floorHeight,Finset.le_inf'_iff] at hr
    exact hr _ (endpoint Q k)
  rw [next_score] at hmin
  exact max_le_max hmin le_rfl

include P in theorem charge {d : ℝ} (hd : |d| = 1) (k : ℕ) :
    max (d * X k) 0 ≤ kept d Q k + travelCost Q k := by
  apply max_le
  · have hb : d * X k - travelCost Q k ≤ floorHeight d Q k := by
      rw [floorHeight, Finset.le_inf'_iff]
      intro j hj
      obtain ⟨ha,he⟩ := mem_Icc.mp hj
      have h1 := history P he (show k+1-j ≤ Q by omega)
      have h2 : |d * (X k - Y j)| ≤ travelCost Q k := by rw [abs_mul,hd,one_mul]; exact h1
      linarith only [(abs_le.mp h2).2]
    exact sub_le_iff_le_add.mp (hb.trans (le_max_left _ _))
  · exact add_nonneg (le_max_right _ _) (GreenWordBudget.pos Q k)

theorem mixed_cost {k : ℕ} (hm : mixed P Q k) : |X k| ≤ travelCost Q k := by
  obtain ⟨j,hj,hne⟩ := hm
  obtain ⟨ha,he⟩ := mem_Icc.mp hj
  rw [live_label,orient] at hne
  have e := GreenSignPrice.mismatch (X k) (Y j)
  rw [ite_eq_right (Ne.symm hne)] at e
  exact e.trans (history P he (by omega))

open scoped Classical in
def mixedMass (u v : ℝ) := ∑ k ∈ (s u v).filter (mixed P Q), m u v k

theorem mixed_bound (hu : 0 ≤ u) (hv : u ≤ v) : mixedMass P Q u v ≤ fee Q u := by
  refine le_trans ?_ (integrated P Q hu hv)
  rw [mixedMass,sum_filter]
  apply sum_le_sum
  intro k _
  split
  · rename_i hm
    exact mul_le_mul_of_nonneg_left (mixed_cost P Q hm) (h_nonneg _ _ _)
  · exact mul_nonneg (h_nonneg _ _ _) (GreenWordBudget.pos Q k)

theorem square_mixed (hu : 0 ≤ u) (hv : u ≤ v) :
    mixedMass P (stride u) u v ≤ 9 * Real.log 4 :=
  (mixed_bound P _ hu hv).trans (fixed hu)

include P in theorem costs (hu : 0 ≤ u) (hv : u ≤ v) {d : ℝ} (hd : |d| = 1) :
    core d Q u v ≤ allArea d u v ∧ allArea d u v ≤ core d Q u v + fee Q u := by
  constructor
  · exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (upper Q d k) (h_nonneg _ _ _)
  · refine le_trans ?_ (add_le_add_right (integrated P Q hu hv) _)
    rw [core,← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (charge P Q hd k) (h_nonneg _ _ _)

theorem whole (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v = min (allArea 1 u v) (allArea (-1) u v) := by
  rw [area_eq_full_window P hu hv,pos_cells hu hv,neg_cells hu hv]
  simp only [allArea,one_mul,neg_one_mul,mul_max_of_nonneg _ _ (h_nonneg _ _ _),mul_zero,mul_neg]

theorem band (hu : 0 ≤ u) (hv : u ≤ v) :
    price Q u v ≤ area P u v ∧ area P u v ≤ price Q u v + fee Q u := by
  have hp := costs P Q hu hv (d := 1) (by norm_num)
  have hn := costs P Q hu hv (d := -1) (by norm_num)
  rw [whole P hu hv,price,← min_add_add_right]
  exact ⟨min_le_min hp.1 hn.1,min_le_min hp.2 hn.2⟩

theorem square_band (hu : 0 ≤ u) (hv : u ≤ v) :
    price (stride u) u v ≤ area P u v ∧ area P u v ≤ price (stride u) u v + 9 * Real.log 4 := by
  obtain ⟨hl,hr⟩ := band P (stride u) hu hv
  exact ⟨hl,hr.trans (add_le_add_right (fixed hu) _)⟩

theorem criterion : CofinalGreenRankArea P ↔ small (fun u v => price (stride u) u v) := by
  constructor
  · exact transfer (g := area P) (by norm_num : (0:ℝ)<1)
      (fun hu hv => by rw [one_mul]; exact (square_band P hu hv).1)
  · exact GreenSparseCylinder.additive (f := area P) (fun hu hv => (square_band P hu hv).2)

#print axioms endpoint
#print axioms exists_time
#print axioms height_iff
#print axioms upper
#print axioms charge
#print axioms mixed_cost
#print axioms mixed_bound
#print axioms square_mixed
#print axioms costs
#print axioms whole
#print axioms band
#print axioms square_band
#print axioms criterion
end GreenWordCore
