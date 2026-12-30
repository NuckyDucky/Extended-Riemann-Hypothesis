import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Filter Real
namespace OrbContinuous.Endpoint

/-- Formula in §55 with m the central multiplicity and r the number of
nonidentity involutions. -/
def kappa (δ : ℝ) (m d r : ℕ) : ℝ :=
  128/35 * (δ * m / d - (1 - δ * ((r + 1 : ℝ)/d))/2)

theorem kappa_ne {δ : ℝ} (hi : Irrational δ) (m d r : ℕ) (hd : 0 < d) :
    kappa δ m d r ≠ 0 := by
  intro hz
  apply hi.ne_rational (↑d) (↑(2*m+r+1 : ℕ))
  push_cast
  unfold kappa at hz
  have hd' : (d:ℝ) ≠ 0 := by positivity
  field_simp at hz ⊢
  linarith

def row (S : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.Ico M (2*M), max (S m) 0) / M

variable {S : ℕ → ℝ} {a : ℝ}

def Drift (S : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, |S m - a * log ((m:ℝ)+1)| ≤ B

theorem bounds {B : ℝ} {M : ℕ} (hM : 0 < M) (ha : 0 ≤ a)
    (hs : ∀ m ≥ M, |S m - a * log ((m:ℝ)+1)| ≤ B) :
    |row S M - a * log M| ≤ B + a * log 2 := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM)
  have hl2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hb := (abs_nonneg _).trans (hs M le_rfl)
  have h (m : ℕ) (h : m ∈ Finset.Ico M (2*M)) :
      a * log M - (B + a * log 2) ≤ max (S m) 0 ∧
      max (S m) 0 ≤ a * log M + (B + a * log 2) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp h
    have he := abs_le.mp (hs m h1)
    have hm' : (M:ℝ) ≤ m := by exact_mod_cast h1
    have hn : (m:ℝ) + 1 ≤ 2 * M := by exact_mod_cast (show m+1 ≤ 2*M by omega)
    have hu := Real.log_le_log (by positivity) hn
    rw [Real.log_mul (by norm_num) hm.ne'] at hu
    have hd := Real.log_le_log hm (show (M:ℝ) ≤ m+1 by linarith)
    constructor
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_left hd ha, mul_nonneg ha hl2]) (le_max_left _ _)
    · rw [max_le_iff]
      constructor
      · linarith [mul_le_mul_of_nonneg_left hu ha]
      · exact add_nonneg (mul_nonneg ha hl) (add_nonneg hb (mul_nonneg ha hl2))
  have l := Finset.sum_le_sum (s := Finset.Ico M (2*M)) (fun i hi => (h i hi).1)
  have u := Finset.sum_le_sum (s := Finset.Ico M (2*M)) (fun i hi => (h i hi).2)
  have hc : (Finset.Ico M (2*M)).card = M := by rw [Nat.card_Ico]; omega
  simp only [Finset.sum_const, hc, nsmul_eq_mul] at l u
  rw [row, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hm, div_le_iff₀ hm]
  constructor <;> linarith

theorem positive (h : Drift S a) (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ M : ℕ in atTop, |row S M - a * log M| ≤ C := by
  obtain ⟨B, _, hs⟩ := h
  obtain ⟨N,hn⟩ := eventually_atTop.mp hs
  refine ⟨B + a * log 2, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ)] with M hN hM
  exact bounds hM ha.le (fun m hm => hn m (hN.trans hm))

theorem negative (h : Drift S a) (ha : a < 0) :
    ∀ᶠ M : ℕ in atTop, row S M = 0 := by
  obtain ⟨B, _, hs⟩ := h
  have hs' : ∀ᶠ m : ℕ in atTop, S m ≤ 0 := by
    have ht : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hs, ht.eventually (eventually_ge_atTop (B / (-a))),
      eventually_gt_atTop (0:ℕ)] with m hm hl hm0
    have hp : (0:ℝ) < m := by exact_mod_cast hm0
    have hb := (div_le_iff₀ (by linarith : 0 < -a)).mp
      (hl.trans (Real.log_le_log hp (show (m:ℝ) ≤ m+1 by linarith)))
    linarith [(abs_le.mp hm).2]
  obtain ⟨N,hn⟩ := eventually_atTop.mp hs'
  filter_upwards [eventually_ge_atTop N] with M hM
  have hz : (∑ m ∈ Finset.Ico M (2*M), max (S m) 0) = 0 :=
    Finset.sum_eq_zero (fun m hmem => max_eq_right (hn m (hM.trans (Finset.mem_Ico.mp hmem).1)))
  rw [row, hz, zero_div]

/-- The logarithmic estimate extends from late rows to every positive row. -/
theorem all_rows (h : Drift S a) (ha : a ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M → row S M ≤ K * (1 + log M) := by
  have eventual : ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℕ in atTop, row S M ≤ K * (1 + log M) := by
    rcases lt_or_gt_of_ne ha with hn|hp
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [negative h hn, eventually_ge_atTop (1:ℕ)] with M hz hm
      rw [hz]
      have hl := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
      linarith
    · obtain ⟨C,hC⟩ := positive h hp
      refine ⟨a + |C|, by positivity, ?_⟩
      filter_upwards [hC, eventually_ge_atTop (1:ℕ)] with M hz hm
      have hl := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
      linarith [(abs_le.mp hz).2, le_abs_self C, mul_nonneg (abs_nonneg C) hl]
  obtain ⟨K,hK,h⟩ := eventual
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let B := ∑ M ∈ Finset.range N, |row S M|
  have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨K+B, by positivity, ?_⟩
  intro M hm
  have hl := log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
  by_cases he : N ≤ M
  · exact (hN M he).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have hle : |row S M| ≤ B :=
      Finset.single_le_sum (f := fun j => |row S j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge he))
    linarith [le_abs_self (row S M), mul_nonneg hb hl, mul_nonneg hK.le hl]

#print axioms all_rows
#print axioms kappa_ne
#print axioms bounds
#print axioms positive
#print axioms negative
end OrbContinuous.Endpoint

namespace OrbContinuous.Dyadic

def rate (U : ℕ → ℝ) (j : ℕ) : ℝ :=
  log (1 + U (2^j)) / ((j:ℝ)*log 2)

def Growth (U : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j : ℕ in atTop, U (2^j) ≤ C * ((2:ℝ)^j)^(a+ε)

variable (U : ℕ → ℝ) (hu : ∀ m, 0 ≤ U m)
include hu

/-- A constant in the dyadic power bound disappears after division by j log 2. -/
theorem le_rate {a : ℝ} (ha : 0 ≤ a) (hg : Growth U a) :
    ∀ b > a, ∀ᶠ j : ℕ in atTop, rate U j ≤ b := by
  intro b hb
  let e := (b-a)/2
  have he : 0 < e := by unfold e; linarith
  obtain ⟨C,hc,h⟩ := hg e he
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop (log (1+C)/(e * log 2)))] with j hj hjp hlarge
  have h₁ := (div_le_iff₀ (mul_pos he hl)).mp hlarge
  have h₂ : (1:ℝ) ≤ ((2:ℝ)^j)^(a+e) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have h₃ := Real.log_le_log (show 0 < 1 + U (2^j) from by linarith [hu (2^j)])
    (show 1 + U (2^j) ≤ (1+C)*((2:ℝ)^j)^(a+e) from by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_pow] at h₃
  rw [rate, div_le_iff₀ (by positivity)]
  have h₄ : b = a + e + e := by unfold e; ring
  rw [h₄]
  linarith

/-- The precise quantifier equivalence used after (256). Boundedness
of the normalized rate is explicit because limsup is real-valued. -/
theorem growth_iff {a : ℝ} (ha : 0 ≤ a)
    (hb : IsBoundedUnder (· ≤ ·) atTop (rate U)) :
    Growth U a ↔ limsup (rate U) atTop ≤ a := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hc : IsCoboundedUnder (· ≤ ·) atTop (rate U) := by
    refine isCoboundedUnder_le_of_le _ (x := 0) ?_
    intro j
    exact div_nonneg (Real.log_nonneg (by linarith [hu (2^j)])) (by positivity)
  rw [limsup_le_iff' hc hb]
  refine ⟨le_rate U hu ha, ?_⟩
  intro h ε he
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [h (a+ε) (by linarith), eventually_gt_atTop (0:ℕ)] with j hj hjp
  rw [rate, div_le_iff₀ (by positivity)] at hj
  have h₁ : 1 + U (2^j) ≤ ((2:ℝ)^j)^(a+ε) := by
    rw [← Real.log_le_log_iff (by linarith [hu (2^j)]) (by positivity),
      Real.log_rpow (by positivity), Real.log_pow]
    exact hj
  linarith

theorem strip_iff {s α a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hb : IsBoundedUnder (· ≤ ·) atTop (rate U))
    (hexp : limsup (rate U) atTop = s * α) :
    Growth U (s*a) ↔ α ≤ a := by
  rw [growth_iff U hu (mul_nonneg hs.le ha) hb, hexp, mul_le_mul_iff_right₀ hs]

omit hu in
theorem log_to_subpower (h : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ M : ℕ in atTop, U M ≤ K * (1 + log M)) : Growth U 0 := by
  obtain ⟨K,hK,h⟩ := h
  intro ε he
  refine ⟨K * (1+1/ε), by positivity, ?_⟩
  have ht : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually h] with j hj
  rw [zero_add, mul_assoc]
  apply le_trans hj
  apply mul_le_mul_of_nonneg_left _ hK.le
  push_cast
  have hx : (0:ℝ) < (2:ℝ)^j := by positivity
  have hu' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at hu'
  have hv : (1:ℝ) ≤ ((2:ℝ)^j)^ε := Real.one_le_rpow (one_le_pow₀ (by norm_num)) he.le
  have hw : log ((2:ℝ)^j) ≤ (((2:ℝ)^j)^ε)/ε := by
    rw [le_div_iff₀ he]
    linarith
  linarith [show (1/ε)*(((2:ℝ)^j)^ε) = (((2:ℝ)^j)^ε)/ε by ring]

#print axioms log_to_subpower
#print axioms le_rate
#print axioms growth_iff
#print axioms strip_iff
end OrbContinuous.Dyadic


namespace OrbContinuous.Endpoint
open OrbContinuous.Dyadic

/-- The equivalences and sign alternatives of Theorem 55.1 from the
dyadic exponent (256), pointwise drift (264) and irrationality.
The coefficient formula is imposed directly, including q₂=(r+1)/d. -/
theorem alternatives (S : ℕ → ℝ) {δ s α : ℝ} (hi : Irrational δ)
    (hs : 0 < s) (ha : 0 ≤ α) (m d r : ℕ) (hd : 0 < d)
    (hb : IsBoundedUnder (· ≤ ·) atTop (rate (row S)))
    (hexp : limsup (rate (row S)) atTop = s * α)
    (hdrift : α = 0 → Drift S (kappa δ m d r * s)) :
    (Growth (row S) 0 ↔ α = 0) ∧
    (α = 0 ↔ ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M → row S M ≤ K * (1 + log M)) ∧
    kappa δ m d r ≠ 0 ∧
    (α = 0 → kappa δ m d r < 0 → ∀ᶠ M : ℕ in atTop, row S M = 0) ∧
    (α = 0 → 0 < kappa δ m d r → ∃ C : ℝ, ∀ᶠ M : ℕ in atTop,
      |row S M - kappa δ m d r * s * log M| ≤ C) := by
  have hu : ∀ M, 0 ≤ row S M := fun M =>
    div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (by positivity)
  have hk := kappa_ne hi m d r hd
  have hiff : Growth (row S) 0 ↔ α = 0 := by
    have ht := strip_iff (row S) hu hs (le_refl (0:ℝ)) hb hexp
    rw [mul_zero] at ht
    exact ht.trans ⟨fun h => le_antisymm h ha, fun h => h.le⟩
  refine ⟨hiff, ⟨fun h => all_rows (hdrift h) (mul_ne_zero hk hs.ne'), ?_⟩,
    hk, fun h hn => negative (hdrift h) (mul_neg_of_neg_of_pos hn hs),
    fun h hp => positive (hdrift h) (mul_pos hp hs)⟩
  rintro ⟨K,hK,h⟩
  exact hiff.mp (log_to_subpower (row S) ⟨K,hK,(eventually_ge_atTop 1).mono (fun M hm => h M hm)⟩)

#print axioms alternatives
end OrbContinuous.Endpoint

