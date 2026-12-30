import GreenReverseBudget
import GreenShiftMarks

/-! Square the combined signed sum. A positive magnitude chosen independently
for each cell gives a quadratic upper bound with an exact error term. -/
noncomputable section
namespace GreenFoldBudget
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget SuperZetaResearch.LiuComparison
open GreenWindowTensor GreenBalanceTransfer GreenWaveCell GreenReverseBudget

def fold (x : ℝ) : ℝ := Real.sqrt (x^2)

theorem fold_eq (x : ℝ) : fold x = |x| := Real.sqrt_sq_eq_abs x

theorem stable (x y : ℝ) : |fold x - fold y| ≤ |x-y| := by
  rw [fold_eq, fold_eq]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem folded_record (u t : ℝ) (d : ℕ) :
    |fold (exactTraceReading (u + ((d+2 : ℕ) : ℝ)*t)) -
      fold (GreenShiftMarks.decode (GreenShiftMarks.record u t d))| ≤
      GreenShift.rho t ^ (d+2) * |exactTraceReading u| :=
  (stable _ _).trans_eq (GreenShiftMarks.residual u t d)

theorem folded_mass (a b : ℝ) :
    (∑ i ∈ s a b, h a b i * fold (X i)) = mass a b := by
  simp only [fold_eq, mass, GreenSignFit.V]

theorem mass_price (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mass a b = 2 * area P a b + |net a b| := by
  rw [read_area P ha hab]
  ring

theorem abs_suffices (P : PlaceChoices) (h : small mass) : CofinalGreenRankArea P := by
  apply transfer (by norm_num : (0:ℝ)<1/2) _ h
  intro a b ha hab
  rw [mass_price P ha hab]
  linarith only [abs_nonneg (net a b)]

def upper (x r : ℝ) := (x^2 + r^2) / (2*r)
def slack (x r : ℝ) := (fold x - r)^2 / (2*r)

/-- A square-only estimate with the precise penalty for an inaccurate scale. -/
theorem correction (x : ℝ) {r : ℝ} (hr : 0 < r) :
    upper x r = fold x + slack x r := by
  rw [upper, slack, fold_eq]
  field_simp
  nlinarith only [sq_abs x]

theorem dominates (x : ℝ) {r : ℝ} (hr : 0 < r) : fold x ≤ upper x r := by
  rw [correction x hr]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

theorem upper_after_error {x y ε : ℝ} (he : 0 < ε) (err : |x-y| ≤ ε) :
    let r := fold y + ε
    fold x ≤ upper x r ∧ upper x r ≤ fold x + ε := by
  intro r
  have hp : 0 ≤ fold y := by rw [fold_eq]; exact abs_nonneg _
  have hr : 0 < r := add_pos_of_nonneg_of_pos hp he
  have h := abs_le.mp ((stable x y).trans err)
  have hp' : 0 ≤ fold x := by rw [fold_eq]; exact abs_nonneg _
  refine ⟨dominates x hr, ?_⟩
  rw [correction x hr, add_le_add_iff_left, slack, div_le_iff₀ (by positivity : 0 < 2*r)]
  have lo : 0 ≤ r - fold x := by unfold r; linarith
  have hi : r - fold x ≤ 2*ε := by unfold r; linarith
  nlinarith only [mul_le_mul_of_nonneg_right hi lo, mul_nonneg he.le hp']

def bill (a b : ℝ) (r : ℕ → ℝ) :=
  ∑ i ∈ s a b, h a b i * upper (X i) (r i)

def penalty (a b : ℝ) (r : ℕ → ℝ) :=
  ∑ i ∈ s a b, h a b i * slack (X i) (r i)

theorem bill_eq (a b : ℝ) (r : ℕ → ℝ) (hr : ∀ i ∈ s a b, 0 < r i) :
    bill a b r = mass a b + penalty a b r := by
  rw [← folded_mass, bill, penalty, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [correction _ (hr i hi), mul_add]

theorem price_eq (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (r : ℕ → ℝ) (hr : ∀ i ∈ s a b, 0 < r i) :
    (bill a b r - |net a b|)/2 = area P a b + penalty a b r / 2 := by
  rw [bill_eq _ _ _ hr, mass_price P ha hab]
  ring

theorem price_bound (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (r : ℕ → ℝ) (hr : ∀ i ∈ s a b, 0 < r i) :
    area P a b ≤ (bill a b r - |net a b|)/2 := by
  rw [price_eq P ha hab r hr]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by norm_num)
  exact sum_nonneg fun i hi => mul_nonneg (h_nonneg a b i)
    (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (hr i hi)).le)

/-- The information needed for each prediction is the approximate signed
reading and a tolerance. Each cell may use a different order and tolerance. -/
theorem adaptive (a b : ℝ) (y ε : ℕ → ℝ) (he : ∀ i ∈ s a b, 0 < ε i)
    (herr : ∀ i ∈ s a b, |X i - y i| ≤ ε i) :
    let r := fun i => fold (y i) + ε i
    mass a b ≤ bill a b r ∧
    bill a b r ≤ mass a b + ∑ i ∈ s a b, h a b i * ε i := by
  intro r
  rw [← folded_mass, bill, ← sum_add_distrib]
  constructor
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (upper_after_error (he i hi) (herr i hi)).1 (h_nonneg a b i)
  · refine sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (upper_after_error (he i hi) (herr i hi)).2 (h_nonneg a b i)

#print axioms fold_eq
#print axioms stable
#print axioms folded_record
#print axioms folded_mass
#print axioms mass_price
#print axioms abs_suffices
#print axioms correction
#print axioms dominates
#print axioms upper_after_error
#print axioms bill_eq
#print axioms price_eq
#print axioms price_bound
#print axioms adaptive
end GreenFoldBudget
