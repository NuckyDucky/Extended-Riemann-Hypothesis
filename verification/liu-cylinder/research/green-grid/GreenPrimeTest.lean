import GreenPrimeExchange

/-! A sharp dual test on the original arithmetic labels. All quantifiers
are finite inside a fixed window. Zero-signal cells have zero weight. -/
noncomputable section
namespace GreenPrimeTest
open Finset PrimeHorn PrimeHorn.AllRanks GreenWindowTensor GreenWaveCell GreenPrimeGram
open GreenBalanceTransfer GreenPrimeExchange FieldTarget DyadicPrimeWindow
open SuperZetaResearch.LiuComparison GreenReverseBudget

variable (u v : ℝ)
def m (k : ℕ) := h u v k * |X k|
def orient (k : ℕ) : ℝ := if 0 ≤ X k then 1 else -1
def witness (k : ℕ) := orient k - slope u v
def center (t : ℕ → ℝ) := ∑ k ∈ s u v, m u v k * t k
def normSq (t : ℕ → ℝ) := ∑ k ∈ s u v, m u v k * (t k)^2
def exposure (t : ℕ → ℝ) (p : ℕ) :=
  ∑ k ∈ s u v, if p ∈ cellIndices k then h u v k * t k else 0
def response (t : ℕ → ℝ) :=
  ∑ p ∈ indices (s u v), discriminant23PrimeLogWeight p * exposure u v t p

theorem sign_cell (k : ℕ) :
    m u v k * orient k = h u v k * X k ∧ (orient k)^2 = 1 := by
  unfold orient m
  split
  · rename_i e
    simp [abs_of_nonneg e]
  · rename_i e
    simp [abs_of_nonpos (le_of_not_ge e)]

theorem mass_eq : (∑ k ∈ s u v, m u v k) = mass u v := rfl

theorem mean_eq : mass u v * slope u v = net u v := by
  by_cases hm : mass u v = 0
  · have hd := abs_eq_zero.mp (le_antisymm ((abs_net u v).trans_eq hm) (abs_nonneg _))
    rw [hm,hd,zero_mul]
  exact mul_div_cancel₀ _ hm

theorem is_centered : center u v (witness u v) = 0 := by
  unfold center witness
  simp only [mul_sub,sum_sub_distrib,(sign_cell u v _).1,← sum_mul,mass_eq]
  rw [mean_eq]
  exact sub_self _

theorem read (t : ℕ → ℝ) :
    response u v t = ∑ k ∈ s u v, h u v k * X k * t k := by
  simp only [response,exposure,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_F _ hk,mul_sum,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ cellIndices k <;> simp [F,hp]
  ring

theorem centered (t : ℕ → ℝ) (ht : center u v t = 0) :
    response u v t = ∑ k ∈ s u v, m u v k * witness u v k * t k := by
  rw [read]
  calc
    _ = (∑ k ∈ s u v, h u v k * X k * t k) - center u v t * slope u v := by rw [ht,zero_mul,sub_zero]
    _ = _ := by
      rw [center,sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← (sign_cell u v k).1,witness]
      ring

theorem optimal :
    response u v (witness u v) = fit u v ∧ normSq u v (witness u v) = fit u v := by
  have he : response u v (witness u v) = fit u v := by
    rw [read,fit_eq]
    have shift : (net u v)^2 / mass u v = net u v * slope u v := by
      rw [GreenBalanceTransfer.slope,sq,mul_div_assoc]
    rw [shift,← mass_eq,net,GreenSignFit.D,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [witness,mul_sub,← (sign_cell u v k).1,mul_assoc,← sq,(sign_cell u v k).2,mul_one]
  refine ⟨he,?_⟩
  rw [← he,centered _ _ _ (is_centered u v)]
  simp only [normSq,sq,mul_assoc]

theorem test (t : ℕ → ℝ) (ht : center u v t = 0) :
    (response u v t)^2 ≤ fit u v * normSq u v t := by
  rw [centered _ _ _ ht,← (optimal u v).2,normSq,normSq]
  have hm (k : ℕ) : 0 ≤ m u v k := mul_nonneg (h_nonneg u v k) (abs_nonneg _)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => mul_nonneg (hm k) (sq_nonneg _))
    (fun k _ => mul_nonneg (hm k) (sq_nonneg _))
  intro k _
  exact le_of_eq (by ring)

def Bound (b : ℝ) := ∀ t : ℕ → ℝ, center u v t = 0 →
    (response u v t)^2 ≤ b * normSq u v t

theorem sharp {b : ℝ} (hb : 0 ≤ b) :
    Bound u v b ↔ fit u v ≤ b := by
  constructor
  · intro h
    have hw := h _ (is_centered u v)
    rw [(optimal u v).1,(optimal u v).2] at hw
    by_contra! bad
    nlinarith only [hw,mul_pos (sub_pos.mpr bad) (hb.trans_lt bad)]
  · intro h t ht
    exact (test u v t ht).trans (mul_le_mul_of_nonneg_right h
      (sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)) (sq_nonneg _)))

theorem every_bill {e b : ℝ} (he : Full u v e) (hb : 0 ≤ b) :
    Bound u v b ↔ e ≤ b := by rw [sharp u v hb,exact_fit u v he]

theorem cofinal_iff (P : PlaceChoices) :
    CofinalGreenRankArea P ↔
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
        Bound U ((1+δ)*U) (2 * Real.exp (κ*U)) := by
  rw [fit_iff]
  unfold small
  have rewrite_bound (a b r : ℝ) : Bound a b (2 * Real.exp r) ↔ fit a b ≤ 2 * Real.exp r :=
    sharp a b (by positivity)
  simp_rw [rewrite_bound]
  simp_rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm (Real.exp _) 2]

#print axioms sign_cell
#print axioms mass_eq
#print axioms mean_eq
#print axioms is_centered
#print axioms read
#print axioms centered
#print axioms optimal
#print axioms test
#print axioms sharp
#print axioms every_bill
#print axioms cofinal_iff
end GreenPrimeTest
