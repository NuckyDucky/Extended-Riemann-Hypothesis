import GreenInsideOut

/-! The directional tests can be fixed before the final sign is known.
Taking their minimum after averaging loses exactly the weighted wrong sign mass. -/
noncomputable section
namespace GreenInsideMean
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWindowTensor GreenPreviousSigns GreenInsideOut GreenPrimeTest
open GreenSquareSampling (stride positive)
open GreenSampleDrift (sample)
open GreenReverseBudget

def test (d : ℝ) (W : History) (k : ℕ) := (label W k - d)/2
def dir (d u v : ℝ) := (mass u v - d * net u v)/2

theorem identity (d u v : ℝ) (W : History) :
    response u v (test d W) = dir d u v - wrong u v W := by
  rw [GreenPrimeTest.read,dir,← mass_eq,net,GreenSignFit.D,mul_sum,← sum_sub_distrib,
    sum_div,wrong,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [test]
  linarith only [GreenSignPrice.agree u v W k]

theorem minimize (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    min (dir 1 u v) (dir (-1) u v) = area P u v := by
  rw [read_area P hu hv,dir,dir,one_mul,neg_one_mul]
  rcases le_total 0 (net u v) with h|h
  · rw [abs_of_nonneg h,min_eq_left (by linarith)]
  · rw [abs_of_nonpos h,min_eq_right (by linarith)]

def avg (u : ℝ) (f : ℕ → ℝ) := (∑ q ∈ moduli u, f q)/(stride u : ℝ)
def memory (P : PlaceChoices) (q : ℕ) := sample P (clock q)
def loss (P : PlaceChoices) (u v : ℝ) := avg u (fun q => wrong u v (memory P q))
def pooled (P : PlaceChoices) (d u : ℝ) (k : ℕ) :=
  avg u (fun q => test d (memory P q) k)
def value (P : PlaceChoices) (d u v : ℝ) := response u v (pooled P d u)
def bill (P : PlaceChoices) (u v : ℝ) := min (value P 1 u v) (value P (-1) u v)

variable (P : PlaceChoices) {u v : ℝ}

theorem exchange (d u v : ℝ) : value P d u v =
    avg u (fun q => response u v (test d (memory P q))) := by
  unfold value avg
  simp_rw [GreenPrimeTest.read]
  unfold pooled avg
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

theorem direction (d u v : ℝ) : value P d u v = dir d u v - loss P u v := by
  rw [exchange,loss,avg,avg]
  simp_rw [identity]
  rw [sum_sub_distrib,sum_const,count,nsmul_eq_mul,sub_div,mul_comm (stride u : ℝ),
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (positive u)).ne']

theorem gap (u v : ℝ) : value P (-1) u v - value P 1 u v = net u v := by
  rw [direction,direction,dir,dir]
  ring

theorem exact_bill (hu : 0 ≤ u) (hv : u ≤ v) :
    bill P u v = area P u v - loss P u v := by
  rw [bill,direction,direction,sub_eq_add_neg,sub_eq_add_neg,
    min_add_add_right,minimize P hu hv,sub_eq_add_neg]

theorem bounded_loss (hu : 0 ≤ u) (hv : u ≤ v) :
    0 ≤ loss P u v ∧ loss P u v ≤ allowance := by
  have hpos : (0:ℝ) < stride u := Nat.cast_pos.mpr (positive u)
  rw [loss,avg]
  constructor
  · refine div_nonneg (sum_nonneg fun q _ => ?_) hpos.le
    unfold wrong
    exact sum_nonneg fun k _ => by
      split
      · exact le_rfl
      · exact mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
  · rw [div_le_iff₀ hpos]
    have e := sum_le_sum (s := moduli u) (f := fun q => wrong u v (memory P q))
      (g := fun _ => allowance) fun q hq => (individual P hu hv hq).1
    rwa [sum_const,count,nsmul_eq_mul,mul_comm (stride u : ℝ)] at e

theorem band (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v - allowance ≤ bill P u v ∧ bill P u v ≤ area P u v := by
  rw [exact_bill P hu hv]
  obtain ⟨hl,hr⟩ := bounded_loss P hu hv
  exact ⟨sub_le_sub_left hr _,sub_le_self _ hl⟩

theorem criterion : CofinalGreenRankArea P ↔ small (bill P) := by
  constructor
  · exact transfer (g := area P) (by norm_num : (0:ℝ) < 1)
      (fun hu hv => by rw [one_mul]; exact (band P hu hv).2)
  · exact GreenSparseCylinder.additive (f := area P)
      (fun hu hv => sub_le_iff_le_add.mp (band P hu hv).1)

theorem failure (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ u ≥ t,
      Real.exp (κ*u) < value P 1 u ((1+δ)*u) ∧
      Real.exp (κ*u) < value P (-1) u ((1+δ)*u) := by
  rw [criterion P] at bad
  unfold small at bad
  push Not at bad
  simpa only [bill,lt_min_iff] using bad

#print axioms identity
#print axioms minimize
#print axioms exchange
#print axioms direction
#print axioms gap
#print axioms exact_bill
#print axioms bounded_loss
#print axioms band
#print axioms criterion
#print axioms failure
end GreenInsideMean
