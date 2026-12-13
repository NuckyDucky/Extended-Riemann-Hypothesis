import OriginalBand

namespace CylinderBand
open PrimeHorn FieldTarget.PrimePairs.ClassReadout
open FieldTarget MinimalCompositum FieldTarget.PrimePairs.TwistPaint
open SuperZetaResearch.LiuComparison
open scoped Classical
noncomputable section

/-- At a residue the entire center lies in the untwisted component. -/
theorem packet_square (t d z l : ℝ) :
    ((t+d-2*z)/6-l/24)^2 + 3*((t-d)/6-l/24)^2 + 2*((t+d+z)/6-l/24)^2 =
    ((t-l/4)^2+d^2+z^2)/6 := by ring

def corr (P : PlaceChoices) (p q : ℕ) :=
  let c := signedPrimeCoefficient P
  (1 + parity (c p) * parity (c q) + c p * c q)/6

theorem corr_eq (P : PlaceChoices) (p q : ℕ) :
    corr P p q = if kindAt P p = kindAt P q then 1/(kindAt P p).size else 0 := by
  rcases possible P p with h|h|h <;> rcases possible P q with k|k|k <;>
    norm_num [corr,kindAt,parity,Kind.size,h,k]

/-- One projection is the residue equality mask. -/
theorem packet_pair (P : PlaceChoices) {p q : ℕ} (hp : unit12 p) (hq : unit12 q) (w : ℝ) :
    project p (twist q w) * corr P p q =
      if paintAt P p = paintAt P q then w / size (paintAt P p) else 0 := by
  rw [one_mark hp hq,corr_eq]
  by_cases h : q%12=p%12
  · by_cases k : kindAt P p = kindAt P q <;> simp [paintAt,size,h,k,div_eq_mul_inv]
  · simp [paintAt,h,Ne.symm h]

def packetTest (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :=
  let a := T-2*R
  let b := T+2*R
  (∑ p ∈ sample N, ∑ q ∈ (sample N).filter (fun q => ¬ closePair H p q),
    project p (twist q (term primeFactor a b l p q)) * corr P p q) +
  (24 * ((l*(1/24))^2 * max (Real.exp b-Real.exp a) 0) -
    2*(l*(1/24)) * ∑ p ∈ sample N, primeFactor p * kernel a b l p p)

theorem packetTest_eq (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :
    packetTest P N H T R l = test P N H T R l := by
  unfold packetTest test collision
  rw [total_size]
  refine congrArg (fun z : ℝ => z + _) (Finset.sum_congr rfl ?_)
  intro p hp
  refine Finset.sum_congr rfl fun q hq => ?_
  exact packet_pair P (sample_unit N p hp) (sample_unit N q (Finset.mem_filter.mp hq).1) _

end
end CylinderBand

#print axioms CylinderBand.packet_square
#print axioms CylinderBand.corr_eq
#print axioms CylinderBand.packet_pair
#print axioms CylinderBand.packetTest_eq
