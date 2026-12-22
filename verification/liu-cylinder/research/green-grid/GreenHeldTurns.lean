import GreenRankCarry
import GreenSignTurns

noncomputable section
namespace GreenHeldTurns
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPrimeTest
open GreenRankCarry GreenSignTurns GreenPreviousSigns
open scoped Classical

variable (P : PlaceChoices) (u v : ℝ)

def green := (s u v).filter fun k => greenStep P (k+1)
def cost := ∑ k ∈ green P u v, |GreenSignTurns.prefix u v (k+1)|
def drift (k : ℕ) := ∑ i ∈ Ico (last P k) (k+1), increment i
def loss := ∑ k ∈ s u v, h u v k * |drift P k|

theorem updates (hv : u ≤ v) :
    R u v (held P) = ∑ k ∈ green P u v, GreenSignTurns.prefix u v (k+1) * jump (held P) k :=
  filtered u v (held P) (greenStep P) hv fun _ _ h => by_contra fun hn => h (no_switch P hn)

theorem green_bound (hv : u ≤ v) : |R u v (held P)| ≤ 2 * cost P u v :=
  GreenSignTurns.bound u v (held P) (greenStep P) hv fun _ _ h =>
    by_contra fun hn => h (no_switch P hn)

theorem actual (W : History) (hv : u ≤ v) :
    |R u v W| ≤ 2 * ∑ k ∈ (s u v).filter (fun k => label W k ≠ label W (k+1)),
      |GreenSignTurns.prefix u v (k+1)| := by
  simpa only [Nat.add_sub_cancel] using
    GreenSignTurns.bound u v W (fun j => label W (j-1) ≠ label W j) hv
      (fun k _ h => by simpa only [Nat.add_sub_cancel] using h)

theorem drift_eq (k : ℕ) : X k - Y (last P k) = drift P k := by
  have ht := travel P ((last_le P k).trans (Nat.le_succ k))
  rw [decode, decode] at ht
  change Y (k+1) = Y (last P k) + drift P k at ht
  rw [next_score] at ht
  exact sub_eq_iff_eq_add.mpr (ht.trans (add_comm _ _))

theorem wrong_bound : wrong u v (held P) ≤ loss P u v := by
  unfold wrong loss
  apply sum_le_sum
  intro k _
  have hm := GreenSignPrice.mismatch (X k) (Y (last P k))
  rw [drift_eq P k] at hm
  rw [held_label, orient, m]
  simpa only [mul_ite, mul_zero] using mul_le_mul_of_nonneg_left hm (h_nonneg u v k)

theorem joint (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ loss P u v + cost P u v := by
  have hr := (le_abs_self _).trans (green_bound P u v hv)
  linarith only [GreenSignPrice.sharp_upper u v (held P) P hu hv, wrong_bound P u v, hr]

#print axioms updates
#print axioms green_bound
#print axioms actual
#print axioms drift_eq
#print axioms wrong_bound
#print axioms joint
end GreenHeldTurns
