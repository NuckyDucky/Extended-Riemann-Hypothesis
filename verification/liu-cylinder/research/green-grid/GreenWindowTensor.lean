import GreenWavePaint
import GreenPrimeGram
import GreenTensorFee
import GreenSignFit

/-! Integrated quaternions of the actual sextic wave and the full green-cut price.
All tensor entries are real. Distinct occurrences may point to the same window. -/
noncomputable section
namespace GreenWindowTensor
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget
open FieldTarget.Spire.Block (integrate ink variance)
open FieldTarget.Spire.Second (jet)
open GreenInkTensor GreenWaveCell GreenPrimeGram

def mass (a b : ℝ) := GreenSignFit.V (s a b) (h a b) X
def net (a b : ℝ) := GreenSignFit.D (s a b) (h a b) X
def raw (a b : ℝ) := ∑ i ∈ s a b, h a b i * (1 + X i ^ 2)
def q (a b : ℝ) := ink (raw a b) (mass a b) (net a b)
def balanceInk (a b : ℝ) := ink (2 * mass a b) (mass a b) (net a b)
def fit (a b : ℝ) := variance (s a b) (h a b) (GreenSignFit.x X) (GreenSignFit.y X)
def gram (a b : ℝ) :=
  ∑ p ∈ indices (s a b), ∑ r ∈ indices (s a b), K (s a b) (h a b) F p r

theorem masses {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mass a b = posBlock a b + negBlock a b ∧ net a b = posBlock a b - negBlock a b := by
  rw [pos_cells ha hab, neg_cells ha hab, ← sum_add_distrib, ← sum_sub_distrib]
  unfold mass net GreenSignFit.V GreenSignFit.D
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [show h a b i * |X i| = |h a b i * X i| by rw [abs_mul, abs_of_nonneg (h_nonneg a b i)]]
    rcases le_total 0 (h a b i * X i) with e|e
    · rw [abs_of_nonneg e, max_eq_left e, max_eq_right (neg_nonpos.mpr e), add_zero]
    · rw [abs_of_nonpos e, max_eq_right e, max_eq_left (neg_nonneg.mpr e), zero_add]
  · rcases le_total 0 (h a b i * X i) with e|e
    · rw [max_eq_left e, max_eq_right (neg_nonpos.mpr e), sub_zero]
    · rw [max_eq_right e, max_eq_left (neg_nonneg.mpr e), zero_sub, neg_neg]

theorem standard_integral (a b : ℝ) :
    integrate (fun i => √(h a b i)) (fun i => √(h a b i) * X i) (s a b).toList =
      jet 1 0 (q a b) := by
  have H := FieldTarget.Spire.Block.weighted (s a b) (h a b) (fun _ => 1) X
    (fun i _ => h_nonneg a b i)
  simp only [mul_one, one_pow] at H
  exact H

theorem balance_integral (a b : ℝ) :
    integrate (fun i => √(h a b i) * GreenSignFit.x X i)
      (fun i => √(h a b i) * GreenSignFit.y X i) (s a b).toList =
      jet 1 0 (balanceInk a b) :=
  GreenSignFit.integrate_eq _ _ _ (fun i _ => h_nonneg _ _ i)

theorem read_area (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    area P a b = (mass a b - |net a b|) / 2 := by
  rw [area_eq_full_window P ha hab, (masses ha hab).1, (masses ha hab).2, GreenJoin.smaller]

theorem tensor_fit (a b : ℝ) :
    lorentz (outer (q a b) (q a b)) = mass a b * fit a b ∧
    lorentz (outer (balanceInk a b) (balanceInk a b)) = mass a b * fit a b := by
  have e : mass a b * fit a b = mass a b ^ 2 - net a b ^ 2 :=
    GreenSignFit.mul_variance _ _ _ (fun i _ => h_nonneg _ _ i)
  simp only [q, balanceInk, lorentz_ink, e, sq, and_self]

theorem tensor_area (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    lorentz (outer (q a b) (q a b)) =
      4 * area P a b * (area P a b + |net a b|) := by
  rw [q, lorentz_ink, read_area P ha hab]
  nlinarith only [sq_abs (net a b)]

theorem gram_split (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gram a b = lorentz (outer (q a b) (q a b)) +
      GreenWaveEnergy.energy (s a b) (h a b) (fun i => |X i|) := by
  rw [tensor_area P ha hab, area_eq_full_window P ha hab]
  exact sextic_remainder ha hab

/-- A cross-window tensor also needs the magnitude of the combined net. -/
theorem join_product (a b c : ℝ) :
    let f := GreenJoin.fee (net a b) (net b c)
    f * (f + |net a b + net b c|) = max (-(kk (outer (q a b) (q b c))) / 3) 0 :=
  GreenTensorFee.fee_ink _ _ _ _ _ _

section Record
open GreenWavePaint
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Plan (I : Type) := Rule (ℝ × ℝ) I ℕ

def saved (r : Plan I) (i : I) : Quaternion ℝ :=
  r.read (fun w n => q w.1 w.2 ^ n) i

theorem power (r : Plan I) (i : I) (hi : i ∈ r.tags) :
    saved r i = q (r.source i).1 (r.source i).2 ^ r.exponent i :=
  r.read_eq _ _ hi

theorem pair (r : Plan I) (i j : I) (hi : i ∈ r.tags) (hj : j ∈ r.tags)
    (ei : r.exponent i = 1) (ej : r.exponent j = 1) :
    outer (saved r i) (saved r j) =
      outer (q (r.source i).1 (r.source i).2) (q (r.source j).1 (r.source j).2) := by
  rw [power r i hi, power r j hj, ei, ej, pow_one, pow_one]

theorem recovered_area (P : PlaceChoices) (r : Plan I) (i : I) (hi : i ∈ r.tags)
    (ei : r.exponent i = 1) {a b : ℝ} (e : r.source i = (a,b))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (-(saved r i).imJ - |(saved r i).imK / FieldTarget.CylinderThesis.Triad.s|) / 2 =
      area P a b := by
  rw [power r i hi, ei, pow_one, e, read_area P ha hab]
  simp only [q, (FieldTarget.Spire.Block.read _ _ _).2.1,
    (FieldTarget.Spire.Block.read _ _ _).2.2]
end Record

#print axioms masses
#print axioms standard_integral
#print axioms balance_integral
#print axioms read_area
#print axioms tensor_fit
#print axioms tensor_area
#print axioms gram_split
#print axioms join_product
#print axioms power
#print axioms pair
#print axioms recovered_area
end GreenWindowTensor
