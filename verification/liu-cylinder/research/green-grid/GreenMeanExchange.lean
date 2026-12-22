import GreenMeanTree
import GreenReverseBudget

/-! Signed means are normalized by absolute mass. The terms below work
on every finite tree of adjacent actual windows, including empty ones. -/
noncomputable section
namespace GreenMeanExchange
open PrimeHorn PrimeHorn.AllRanks GreenWindowTensor GreenBalanceTransfer GreenMeanTree
open GreenReverseBudget

def volume : Tree → ℝ
  | .leaf d j => 2*j + |d|
  | .join l r => volume l + volume r

def change (L R A B : ℝ) := L*R/(L+R) * (A/L - B/R)^2

def energy : Tree → ℝ
  | .leaf d j => let m := 2*j + |d|; m - d^2/m
  | .join l r => energy l + energy r + change (volume l) (volume r) (total l) (total r)

theorem split {L R A B : ℝ} (hl : |A| ≤ L) (hr : |B| ≤ R) :
    L+R-(A+B)^2/(L+R) = (L-A^2/L) + (R-B^2/R) + change L R A B := by
  rcases ((abs_nonneg _).trans hl).eq_or_lt with hz|lp
  · have ha := abs_eq_zero.mp (hl.trans_eq hz.symm |>.antisymm (abs_nonneg _))
    simp [← hz, ha, change]
  rcases ((abs_nonneg _).trans hr).eq_or_lt with hz|rp
  · have hb := abs_eq_zero.mp (hr.trans_eq hz.symm |>.antisymm (abs_nonneg _))
    simp [← hz, hb, change]
  have hp := add_pos lp rp
  unfold change
  field_simp
  ring

theorem zero_price_leaf (d : ℝ) : energy (.leaf d 0) = 0 := by
  by_cases hd : d = 0
  · simp [energy,hd]
  · simp only [energy,mul_zero,zero_add,← sq_abs d]
    field_simp
    ring

theorem assembly {P : PlaceChoices} {u v : ℝ} {t : Tree} (h : Covers P u v t) :
    volume t = mass u v ∧ energy t = fit u v := by
  induction h with
  | leaf hu hv =>
    rw [volume,energy,read_area _ hu hv,fit_eq]
    simp only [show ∀ m d : ℝ, 2*((m-|d|)/2)+|d| = m by intros; ring, and_self]
  | join hu hv hw hl hr il ir =>
    rw [volume,energy,il.1,ir.1,il.2,ir.2,(actual hl).1,(actual hr).1,
      fit_eq,fit_eq,fit_eq,(GreenBalanceTransfer.append hu hv hw).1,
      (GreenBalanceTransfer.append hu hv hw).2,split (abs_net _ _) (abs_net _ _)]
    exact ⟨rfl,rfl⟩

theorem price_band {P : PlaceChoices} {u v : ℝ} {t : Tree}
    (hu : 0 ≤ u) (hv : u ≤ v) (h : Covers P u v t) :
    area P u v ≤ energy t / 2 ∧ energy t / 2 ≤ 2 * area P u v := by
  rw [(assembly h).2]
  exact sandwich _ hu hv

theorem exact_threshold {P : PlaceChoices} {u v B : ℝ} {t : Tree}
    (hu : 0 ≤ u) (hv : u ≤ v) (h : Covers P u v t) (hb : 0 ≤ B) :
    area P u v ≤ B ↔ volume t * energy t ≤ 4*B*(B+|total t|) := by
  rw [(assembly h).1,(assembly h).2,(actual h).1,← (tensor_fit u v).1,
    ← not_lt,tensor_test P hu hv hb,not_lt]

theorem mean_deficit {P : PlaceChoices} {u v : ℝ} {t : Tree}
    (hu : 0 ≤ u) (hv : u ≤ v) (h : Covers P u v t) :
    2 * area P u v = volume t * (1 - |total t / volume t|) := by
  rw [(assembly h).1,(actual h).1,read_area P hu hv]
  have hm := abs_net u v
  rcases ((abs_nonneg _).trans hm).eq_or_lt with he|hp
  · have hd := abs_eq_zero.mp (le_antisymm (hm.trans_eq he.symm) (abs_nonneg _))
    simp [← he,hd]
  rw [abs_div,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

/-- A single successful start works simultaneously for every subdivision. -/
theorem all_trees (P : PlaceChoices) :
    CofinalGreenRankArea P ↔
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
        ∀ T : Tree, Covers P U ((1+δ)*U) T → energy T / 2 ≤ Real.exp (κ*U) := by
  rw [fit_iff]
  constructor
  · intro good κ hk hk'
    obtain ⟨δ,hd,H⟩ := good κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,he⟩ := H (max t 0)
    refine ⟨U,(le_max_left _ _).trans hU,(le_max_right _ _).trans hU,fun T h => ?_⟩
    rw [(assembly h).2]
    exact he
  · intro good κ hk hk'
    obtain ⟨δ,hd,H⟩ := good κ hk hk'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,hp,he⟩ := H t
    have hw : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hp]
    have cov := Covers.leaf (P := P) hp hw
    have step := he _ cov
    rw [(assembly cov).2] at step
    exact ⟨U,hU,step⟩

#print axioms split
#print axioms zero_price_leaf
#print axioms assembly
#print axioms price_band
#print axioms exact_threshold
#print axioms mean_deficit
#print axioms all_trees
end GreenMeanExchange
