import GreenPrimeTest

/-! Read a previous imaginary quaternion on each cell. A wrong sign is
charged by actual absolute mass, so zero cells cost nothing. The choice
of previous data is a parameter. No availability hypothesis is inferred. -/
noncomputable section
namespace GreenPreviousSigns
open Finset GreenPrimeTest GreenWindowTensor GreenBalanceTransfer GreenWaveCell
open PrimeHorn PrimeHorn.AllRanks GreenLinkedTriangles GreenQuaternionMark

abbrev History := ℕ → DualNumber (Quaternion ℝ)
def label (W : History) (k : ℕ) : ℝ := if 0 ≤ axis (unmark (W k)) then 1 else -1
theorem recorded (q : ℕ → Quaternion ℝ) (k : ℕ) :
    label (fun i => mark (q i)) k = if 0 ≤ (q k).imK then 1 else -1 := by
  rw [label,recover]
  rfl

variable (u v : ℝ) (W : History)
def priorMean := center u v (label W) / mass u v
def probe (k : ℕ) := label W k - priorMean u v W
def wrong := ∑ k ∈ s u v, if orient k = label W k then 0 else m u v k
def R := response u v (probe u v W)

theorem prior_mean_eq : mass u v * priorMean u v W = center u v (label W) := by
  by_cases hm : mass u v = 0
  · have hx : |center u v (label W)| ≤ mass u v := by
      rw [center,← mass_eq]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ => ?_)
      have hp : 0 ≤ m u v k := mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
      rw [abs_mul,abs_of_nonneg hp,label]
      split <;> simp
    rw [hm,zero_mul]
    exact (abs_eq_zero.mp (le_antisymm (hx.trans_eq hm) (abs_nonneg _))).symm
  exact mul_div_cancel₀ _ hm

theorem probe_centered : center u v (probe u v W) = 0 := by
  simp only [center,probe,mul_sub,sum_sub_distrib,← sum_mul,mass_eq,prior_mean_eq]
  exact sub_self _

theorem completion (t : ℕ → ℝ) (ht : center u v t = 0) :
    fit u v = 2 * response u v t - normSq u v t +
      normSq u v (fun k => witness u v k - t k) := by
  rw [← (optimal u v).2,centered u v t ht,normSq,normSq,normSq,
    mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem wrong_sq (k : ℕ) :
    m u v k * (orient k - label W k)^2 =
      4 * (if orient k = label W k then 0 else m u v k) := by
  unfold orient label
  split_ifs <;> norm_num at * <;> ring

theorem error :
    normSq u v (fun k => witness u v k - probe u v W k) =
      4*wrong u v W - mass u v * (slope u v - priorMean u v W)^2 := by
  let d := slope u v - priorMean u v W
  have zero : (∑ k ∈ s u v, m u v k * (witness u v k - probe u v W k)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((is_centered u v).trans (probe_centered u v W).symm)
  calc
    _ = 4*wrong u v W - mass u v * d^2 -
        (∑ k ∈ s u v, m u v k * (witness u v k - probe u v W k)) * (2*d) := by
      rw [normSq,wrong,mul_sum,← mass_eq,sum_mul,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← wrong_sq u v W k,witness,probe]
      unfold d
      ring
    _ = _ := by rw [zero,zero_mul,sub_zero]

theorem exact_energy :
    fit u v = 2 * R u v W - normSq u v (probe u v W) +
      4 * wrong u v W - mass u v * (slope u v - priorMean u v W)^2 := by
  rw [completion u v _ (probe_centered u v W),error,R]
  ring

theorem upper (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ R u v W + 2 * wrong u v W := by
  have hb := (sandwich P hu hv).1
  have hn : 0 ≤ normSq u v (probe u v W) := sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (h_nonneg u v k) (abs_nonneg _)) (sq_nonneg _)
  have hq := mul_nonneg ((abs_nonneg _).trans (abs_net u v))
    (sq_nonneg (slope u v - priorMean u v W))
  linarith only [hb,hn,hq,exact_energy u v W]

theorem either_large (P : PlaceChoices) (hu : 0 ≤ u) (hv : u ≤ v)
    {B : ℝ} (bad : B < area P u v) :
    B/2 < R u v W ∨ B/4 < wrong u v W := by
  by_contra! hn
  linarith only [hn.1,hn.2,bad,upper u v W P hu hv]

/-- In each window allow only the histories supplied by a specified rule. -/
theorem sufficient (P : PlaceChoices) (available : ℝ → ℝ → History → Prop)
    (bound : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
      ∃ z, available U ((1+δ)*U) z ∧
        R U ((1+δ)*U) z ≤ Real.exp (κ*U)/2 ∧
        wrong U ((1+δ)*U) z ≤ Real.exp (κ*U)/4) :
    CofinalGreenRankArea P := by
  intro κ hk hh
  obtain ⟨δ,hd,h⟩ := bound κ hk hh
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,z,_,hr,hw⟩ := h (max t 0)
  obtain ⟨ht,hu⟩ := max_le_iff.mp hU
  have hv : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hu]
  exact ⟨U,ht,(upper _ _ z P hu hv).trans (by linarith only [hr,hw])⟩

#print axioms recorded
#print axioms prior_mean_eq
#print axioms probe_centered
#print axioms completion
#print axioms wrong_sq
#print axioms error
#print axioms exact_energy
#print axioms upper
#print axioms either_large
#print axioms sufficient
end GreenPreviousSigns
