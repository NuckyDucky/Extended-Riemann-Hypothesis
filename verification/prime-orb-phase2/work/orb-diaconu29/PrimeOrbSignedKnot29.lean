import TurnTent
import PaintPath
import FourthGaps

/-! Signed compact overlaps. The determinant of the two successive
displacements is an exact sum of hinge contributions. -/
noncomputable section
namespace PrimeOrb.Knot
open Finset FieldTarget.CylinderThesis.TurnPulse
open FieldTarget.Spire FieldTarget.Spire.Second
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4700
variable {ι : Type*} {u x v p r : ℝ}

def Hinge (b y : ℝ) := max (y-b) 0

theorem expand (hr : 0 < r) (hr' : r < 1) (hp : 0 < p) (y : ℝ) :
    tent r (y/p) =
      (Hinge (r*p) y - (1+r)*Hinge p y + r*Hinge (p/r) y)/p := by
  have rp : r*p ≤ p := by nlinarith
  have pr : p ≤ p/r := (le_div_iff₀ hr).mpr (by nlinarith)
  have id : 1-r*(y/p) = (p-r*y)/p := by field_simp
  have id' : y/p-r = (y-r*p)/p := by field_simp
  unfold tent Hinge
  rw [id,id']
  by_cases h : y ≤ p
  · rw [min_eq_left ((div_le_div_iff_of_pos_right hp).mpr (by nlinarith)),
        max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans pr)),
        mul_zero,sub_zero,mul_zero,add_zero,max_comm]
    rcases le_total 0 (y-r*p) with h'|h'
    · rw [max_eq_left h',max_eq_left (div_nonneg h' hp.le)]
    · rw [max_eq_right h',max_eq_right (div_nonpos_of_nonpos_of_nonneg h' hp.le),zero_div]
  · have hy := le_of_not_ge h
    rw [min_eq_right ((div_le_div_iff_of_pos_right hp).mpr (by nlinarith)),
        max_eq_left (sub_nonneg.mpr (rp.trans hy)),max_eq_left (sub_nonneg.mpr hy)]
    by_cases endpt : y ≤ p/r
    · have t := (le_div_iff₀ hr).mp endpt
      rw [max_eq_right (div_nonneg (by linarith) hp.le),max_eq_right (sub_nonpos.mpr endpt)]
      ring
    · have t := (div_le_iff₀ hr).mp (le_of_not_ge endpt)
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge endpt))]
      field_simp
      ring

def gap (F : ℝ → ℝ) (u x v : ℝ) :=
  (v-x)*F u + (x-u)*F v - (v-u)*F x

def strokePair (F : ℝ → ℝ) (u x v : ℝ) :=
  jump (u,F u) (x,F x) * jump (x,F x) (v,F v)

theorem oriented (F : ℝ → ℝ) (u x v : ℝ) :
    (strokePair F u x v).imI = gap F u x v := by
  simp [strokePair,jump,gap]
  ring

def kernel (u x v b : ℝ) :=
  if u < b ∧ b < v then (min x b - u)*(v - max x b) else 0

theorem single (hu : u ≤ x) (hv : x ≤ v) (b : ℝ) :
    gap (Hinge b) u x v = kernel u x v b := by
  have le := hu.trans hv
  unfold kernel gap Hinge
  by_cases lo : b ≤ u
  · rw [ite_eq_right (fun h => h.1.not_ge lo),max_eq_left (sub_nonneg.mpr lo),
      max_eq_left (sub_nonneg.mpr (lo.trans le)),max_eq_left (sub_nonneg.mpr (lo.trans hu))]
    ring
  by_cases hi : v ≤ b
  · rw [ite_eq_right (fun h => h.2.not_ge hi),max_eq_right (sub_nonpos.mpr (le.trans hi)),
      max_eq_right (sub_nonpos.mpr hi),max_eq_right (sub_nonpos.mpr (hv.trans hi))]
    ring
  have h : u < b ∧ b < v := ⟨lt_of_not_ge lo, lt_of_not_ge hi⟩
  rw [ite_eq_left h,max_eq_right (sub_nonpos.mpr h.1.le),max_eq_left (sub_nonneg.mpr h.2.le)]
  rcases le_total x b with xb|bx
  · rw [max_eq_right (sub_nonpos.mpr xb),min_eq_left xb,max_eq_right xb]; ring
  · rw [max_eq_left (sub_nonneg.mpr bx),min_eq_right bx,max_eq_left bx]; ring

theorem kernel_pos (hu : u < x) (hv : x < v) (b : ℝ) (h : u < b ∧ b < v) :
    0 < kernel u x v b := by
  rw [kernel, ite_eq_left h]
  exact mul_pos (sub_pos.mpr (lt_min hu h.1)) (sub_pos.mpr (max_lt hv h.2))

theorem kernel_nonneg (hu : u ≤ x) (hv : x ≤ v) (b : ℝ) :
    0 ≤ kernel u x v b := by
  unfold kernel
  split
  · next h => exact mul_nonneg (sub_nonneg.mpr (le_min hu h.1.le)) (sub_nonneg.mpr (max_le hv h.2.le))
  · exact le_rfl

variable (S : Finset ι) (P a : ι → ℝ)

def signal (r y : ℝ) := ∑ i ∈ S, a i * tent r (y/P i)

def breaks (r : ℝ) : Finset ℝ :=
  S.biUnion fun i => {r * P i,P i,P i / r}

def changeAt (r p a b : ℝ) :=
  (if b = r*p then a/p else 0) -
  (if b = p then (1+r)*(a/p) else 0) +
  (if b = p/r then r*(a/p) else 0)

def slopeJump (r b : ℝ) := ∑ i ∈ S, changeAt r (P i) (a i) b

def down (r : ℝ) := (breaks S P r).filter fun b => slopeJump S P a r b < 0

theorem decompose (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i) (y : ℝ) :
    signal S P a r y = ∑ b ∈ breaks S P r, slopeJump S P a r b * Hinge b y := by
  unfold signal slopeJump
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have left : r*P i ∈ breaks S P r := mem_biUnion.mpr ⟨i,hi,by simp⟩
  have mid : P i ∈ breaks S P r := mem_biUnion.mpr ⟨i,hi,by simp⟩
  have right : P i/r ∈ breaks S P r := mem_biUnion.mpr ⟨i,hi,by simp⟩
  rw [expand hr hr' (hp i hi)]
  simp only [changeAt,add_mul,sub_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',left,mid,right,if_true]
  ring

theorem area_sum (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hu : u ≤ x) (hv : x ≤ v) :
    (strokePair (signal S P a r) u x v).imI =
      ∑ b ∈ breaks S P r, slopeJump S P a r b * kernel u x v b := by
  rw [oriented,gap,decompose S P a hr hr' hp u,decompose S P a hr hr' hp v,
      decompose S P a hr hr' hp x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← single hu hv b,gap]
  ring

theorem contributions (hu : u ≤ x) (hv : x ≤ v)
    (clean : ∀ b ∈ down S P a r, ¬ (u < b ∧ b < v)) (b : ℝ) (hb : b ∈ breaks S P r) :
    0 ≤ slopeJump S P a r b * kernel u x v b := by
  by_cases h : u < b ∧ b < v
  · exact mul_nonneg (le_of_not_gt fun neg => clean b (mem_filter.mpr ⟨hb,neg⟩) h)
      (kernel_nonneg hu hv b)
  · rw [kernel,ite_eq_right h,mul_zero]

theorem chord (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hu : u ≤ x) (hv : x ≤ v)
    (clean : ∀ b ∈ down S P a r, ¬ (u < b ∧ b < v)) :
    (v-u) * signal S P a r x ≤ (v-x)*signal S P a r u + (x-u)*signal S P a r v := by
  apply sub_nonneg.mp
  change 0 ≤ gap (signal S P a r) u x v
  rw [← oriented,area_sum S P a hr hr' hp hu hv]
  exact sum_nonneg (contributions S P a hu hv clean)

theorem positive_iff (hr : 0 < r) (hr' : r < 1) (hp : ∀ i ∈ S, 0 < P i)
    (hu : u < x) (hv : x < v)
    (clean : ∀ b ∈ down S P a r, ¬ (u < b ∧ b < v)) :
    0 < (strokePair (signal S P a r) u x v).imI ↔
      ∃ b ∈ breaks S P r, u < b ∧ b < v ∧ 0 < slopeJump S P a r b := by
  rw [area_sum S P a hr hr' hp hu.le hv.le]
  constructor
  · intro h
    by_contra no
    apply h.not_ge
    apply sum_nonpos
    intro b hb
    by_cases inside : u < b ∧ b < v
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun pos =>
        no ⟨b,hb,inside.1,inside.2,pos⟩) (kernel_nonneg hu.le hv.le b)
    · rw [kernel,ite_eq_right inside,mul_zero]
  · rintro ⟨b,hb,lo,hi,pos⟩
    exact sum_pos' (contributions S P a hu.le hv.le clean)
      ⟨b,hb,mul_pos pos (kernel_pos hu hv b ⟨lo,hi⟩)⟩

end PrimeOrb.Knot
end
#print axioms PrimeOrb.Knot.oriented
#print axioms PrimeOrb.Knot.expand
#print axioms PrimeOrb.Knot.single
#print axioms PrimeOrb.Knot.area_sum
#print axioms PrimeOrb.Knot.chord
#print axioms PrimeOrb.Knot.positive_iff

