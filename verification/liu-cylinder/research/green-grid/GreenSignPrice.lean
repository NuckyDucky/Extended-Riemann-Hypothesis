import GreenPreviousSigns
import GreenWaveTransfer

/-! A direct, sharper comparison for signed predictions. We keep the
signed response intact and apply the estimate to the actual dyadic carry. -/
noncomputable section
namespace GreenSignPrice
open Finset GreenPrimeTest GreenWindowTensor GreenBalanceTransfer GreenWaveCell
open PrimeHorn PrimeHorn.AllRanks GreenLinkedTriangles GreenQuaternionMark
open GreenPreviousSigns
variable (u v : ℝ) (W : History)

theorem prior_unit : |priorMean u v W| ≤ 1 := by
  have hx : |center u v (label W)| ≤ mass u v := by
    rw [center,← mass_eq]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ => ?_)
    have hp : 0 ≤ m u v k := mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
    rw [abs_mul,abs_of_nonneg hp,label]
    split <;> simp
  rcases ((abs_nonneg _).trans hx).eq_or_lt with he|hp
  · simp [priorMean,← he]
  rw [priorMean,abs_div,abs_of_pos hp]
  exact (div_le_one hp).mpr hx

theorem agree (k : ℕ) :
    h u v k * X k * label W k =
      m u v k - 2*(if orient k = label W k then 0 else m u v k) := by
  rw [← (sign_cell u v k).1]
  unfold orient label
  split_ifs <;> norm_num at * <;> ring

theorem paired :
    R u v W = mass u v - 2*wrong u v W - net u v * priorMean u v W := by
  rw [R,GreenPrimeTest.read,← mass_eq,wrong,mul_sum,← sum_sub_distrib,
    net,GreenSignFit.D,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [probe,mul_sub,agree]

theorem price (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v = wrong u v W +
      (R u v W + net u v * priorMean u v W - |net u v|)/2 := by
  rw [read_area P hu hv,paired]
  ring

theorem sharp_upper (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ wrong u v W + R u v W / 2 := by
  have he : net u v * priorMean u v W ≤ |net u v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (prior_unit u v W)
  rw [price u v W P hu hv]
  linarith only [he]

theorem alternatives (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v)
    {B : ℝ} (bad : B < area P u v) :
    B < R u v W ∨ B/2 < wrong u v W := by
  by_contra! hn
  linarith only [hn.1,hn.2,bad,sharp_upper u v W P hu hv]

theorem sufficient (P : PlaceChoices) (available : ℝ → ℝ → History → Prop)
    (bound : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
      ∃ z, available U ((1+δ)*U) z ∧
        R U ((1+δ)*U) z ≤ Real.exp (κ*U) ∧
        wrong U ((1+δ)*U) z ≤ Real.exp (κ*U)/2) :
    CofinalGreenRankArea P := by
  intro κ hk hh
  obtain ⟨δ,hd,h⟩ := bound κ hk hh
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,z,_,hr,hw⟩ := h (max t 0)
  obtain ⟨ht,hu⟩ := max_le_iff.mp hU
  have hv : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hu]
  exact ⟨U,ht,(sharp_upper _ _ z P hu hv).trans (by linarith only [hr,hw])⟩

theorem perfect (h : ∀ k ∈ s u v, label W k = orient k) :
    wrong u v W = 0 ∧ R u v W = fit u v := by
  have hz : wrong u v W = 0 := sum_eq_zero fun k hk => by rw [h k hk,ite_eq_left rfl]
  have hm : priorMean u v W = slope u v := by
    unfold priorMean center GreenBalanceTransfer.slope net GreenSignFit.D
    congr 1
    exact sum_congr rfl fun k hk => by rw [h k hk,(sign_cell u v k).1]
  refine ⟨hz,?_⟩
  rw [paired,hz,hm,fit_eq,GreenBalanceTransfer.slope,sq,mul_div_assoc]
  ring

def saved (a : ℕ) (i j : ℕ → ℝ) : History :=
  fun k => mark (ink (i k) (j k) (GreenWaveTransfer.old a k))

theorem mismatch (x y : ℝ) :
    (if (if 0 ≤ x then (1:ℝ) else -1) = (if 0 ≤ y then 1 else -1)
      then 0 else |x|) ≤ |x-y| := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [hx,hy]
  · norm_num [hx,hy,abs_of_nonneg hx]
    linarith [le_abs_self (x-y)]
  · norm_num [hx,hy,abs_of_nonpos (le_of_not_ge hx)]
    linarith [neg_le_abs (x-y)]
  · simp [hx,hy]

theorem carry_error (a : ℕ) (ha : 0 < a) (i j : ℕ → ℝ) :
    let U := Real.log a
    let V := Real.log (2*(a:ℝ))
    wrong U V (saved a i j) ≤
      ∑ k ∈ s U V, h U V k * |GreenWaveTransfer.newPart a k| := by
  dsimp only [wrong]
  apply sum_le_sum
  intro k hk
  rw [GreenWaveTransfer.full_range ha] at hk
  have eq : label (saved a i j) k = if 0 ≤ GreenWaveTransfer.old a k then 1 else -1 :=
    recorded (fun r => ink (i r) (j r) (GreenWaveTransfer.old a r)) k
  have hd := mismatch (X k) (GreenWaveTransfer.old a k)
  rw [show X k - GreenWaveTransfer.old a k = GreenWaveTransfer.newPart a k by
    rw [GreenWaveTransfer.cell hk]; ring] at hd
  rw [eq,orient,m]
  simpa only [mul_ite,mul_zero] using
    mul_le_mul_of_nonneg_left hd (h_nonneg (Real.log a) (Real.log (2*(a:ℝ))) k)

#print axioms prior_unit
#print axioms agree
#print axioms paired
#print axioms price
#print axioms sharp_upper
#print axioms alternatives
#print axioms sufficient
#print axioms perfect
#print axioms mismatch
#print axioms carry_error
end GreenSignPrice
