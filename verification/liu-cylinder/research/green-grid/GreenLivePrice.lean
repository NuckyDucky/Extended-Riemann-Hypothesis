import GreenSustain
import GreenCarryCriterion

/-! Apply the earlier live error to the same arithmetic as the green marks.
All estimates use the entire original window. No bound on green gaps is assumed. -/
noncomputable section
namespace GreenLivePrice
open PrimeHorn PrimeHorn.AllRanks GreenWaveCell GreenRankCarry GreenPreviousSigns
open GreenCarryCriterion GreenSampleSharp GreenTraffic

def allowance (u v : ℝ) := 4 * (tail u - tail v)

variable (P : PlaceChoices) {u v : ℝ}

theorem live_change (k : ℕ) :
    X k = Y k + up P k - down P k := by
  rw [← next_score,update,step P,add_sub_assoc]

theorem original (hu : 0 ≤ u) (hv : u ≤ v) :
    wrong u v (paint P) ≤ allowance u v ∧
    |area P u v - GreenSparseRead.price id u v| ≤ allowance u v ∧
    0 ≤ greenTurns P u v + correction P u v - turns P u v ∧
    greenTurns P u v + correction P u v - turns P u v ≤ 4 * allowance u v := by
  have h := GreenSquareSampling.live P hu hv
  rw [green_exact P hv,turns,← GreenSignTurns.by_parts u v (paint P) hv]
  simpa only [GreenSquareSampling.E,one_mul,allowance] using h

theorem price (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v ≤ allowance u v + turns P u v / 2 := by
  rw [turns,← GreenSignTurns.by_parts u v (paint P) hv]
  exact (GreenSignPrice.sharp_upper u v (paint P) P hu hv).trans
    (add_le_add_left (original P hu hv).1 _)

theorem expensive (hu : 0 ≤ u) (hv : u ≤ v) {B : ℝ} (hb : B < area P u v) :
    2 * (B - allowance u v) < turns P u v := by
  linarith only [hb, price P hu hv]

#print axioms live_change
#print axioms original
#print axioms price
#print axioms expensive
end GreenLivePrice
