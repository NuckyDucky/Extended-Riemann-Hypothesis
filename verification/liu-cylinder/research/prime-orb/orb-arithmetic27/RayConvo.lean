import RaySmooth
import RayPrimeK

/-! ## Finite convolution of the ordinary prime sums and the parity kernel -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {A z L H : ℝ} {P : Finset Prime}

def spread (w : Weight) (A z u : ℝ) :=
  parity u * inc w (z-A-u) (2*A)

def sliceAt (w : Weight) (A z : ℝ) (p : Prime) (u : ℝ) :=
  w p * (parity u * box (-A) A (loc p-z+u))

lemma slice_int (w : Weight) (A z : ℝ) (p : Prime) (x y : ℝ) :
    IntervalIntegrable (sliceAt w A z p) volume x y :=
  (parity_box_add_int (loc p-z) (-A) A x y).const_mul (w p)

lemma slice_eq (w : Weight) (ha : 0 ≤ A) {u : ℝ}
    (cover : ∀ p, z-A-u ≤ loc p → loc p < z+A-u → p ∈ P) :
    ∑ p ∈ P, sliceAt w A z p u = spread w A z u := by
  have e := box_score (P := P) w (t := z-u) (l := -A) (r := A)
    (by linarith only [ha]) (fun p l r => cover p (by linarith only [l]) (by linarith only [r]))
  rw [show z-u+A=z-A-u+2*A by ring,show z-u+ -A=z-A-u by ring] at e
  rw [spread,inc,← e,score,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sliceAt,show loc p-z+u = loc p-(z-u) by ring]
  ring

lemma spread_int (w : Weight) (ha : 0 ≤ A) (z l r : ℝ) (le : l ≤ r) :
    IntervalIntegrable (spread w A z) volume l r := by
  refine (int_sum (S := upTo (z+A-l)) (f := sliceAt w A z)
    (fun p _ => slice_int w A z p l r)).congr ?_
  intro u hu
  rw [Set.uIoc_of_le le] at hu
  exact slice_eq w ha (fun p _ top => mem_upTo.mpr (by linarith only [top,hu.1]))

lemma slice_integral (w : Weight) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (cover : ∀ u ∈ Set.Icc (0:ℝ) L, ∀ p, z-A-u ≤ loc p → loc p < z+A-u → p ∈ P) :
    (∫ u in (0:ℝ)..L, spread w A z u) =
    ∑ p ∈ P, ∫ u in (0:ℝ)..L, sliceAt w A z p u := by
  rw [← intervalIntegral.integral_finsetSum (f := sliceAt w A z)
    (fun p _ => slice_int w A z p 0 L)]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [Set.uIcc_of_le hL] at hu
  exact (slice_eq w ha (cover u hu)).symm

lemma smooth_score (w : Weight) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (cover : ∀ u ∈ Set.Icc (0:ℝ) L, ∀ p, z-A-u ≤ loc p → loc p < z+A-u → p ∈ P) :
    score P w z (smooth (-A) A L) = ∫ u in (0:ℝ)..L, spread w A z u := by
  rw [slice_integral w ha hL cover]
  apply sum_congr rfl
  intro p _
  unfold sliceAt smooth
  rw [intervalIntegral.integral_const_mul]

lemma parity_at_int (w : Weight) (p : Prime) (x y : ℝ) :
    IntervalIntegrable (fun v => w p * parity (v-loc p)) volume x y := by
  have a : IntervalIntegrable (fun v => parity (v-loc p)) volume x y := by
    simpa using (parity_int (x-loc p) (y-loc p)).comp_sub_right (loc p)
  exact a.const_mul (w p)

lemma slice_full (w : Weight) (ha : 0 ≤ A) (hH : 0 ≤ H) (zH : z+A ≤ H) (p : Prime) :
    (∫ u in (0:ℝ)..H, sliceAt w A z p u) = ∫ v in (z-A)..(z+A), w p*parity (v-loc p) := by
  unfold sliceAt
  simp_rw [box_add (loc p-z)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,
    full_box hH (by linarith only [ha]) (by linarith only [zH,loc_pos p]),
    show -A-(loc p-z) = z-A-loc p by ring,show A-(loc p-z) = z+A-loc p by ring]

lemma full_integral (w : Weight) (ha : 0 ≤ A) (hH : 0 ≤ H) (zH : z+A ≤ H) :
    (∫ u in (0:ℝ)..H, spread w A z u) =
      ∫ v in (z-A)..(z+A), ∑ p ∈ upTo H, w p*parity (v-loc p) := by
  rw [slice_integral (P := upTo H) w ha hH (fun u hu p _ hp =>
    mem_upTo.mpr (by linarith only [zH,hp,hu.1])),
    intervalIntegral.integral_finsetSum (f := fun p v => w p*parity (v-loc p))
      (fun p _ => parity_at_int w p _ _)]
  exact sum_congr rfl (fun p _ => slice_full w ha hH zH p)

lemma parity_finite (w : Weight) {v H : ℝ} (hv : v ≤ H) :
    parityScore w v = ∑ p ∈ upTo H, w p*parity (v-loc p) := by
  refine sum_subset (fun p h => mem_upTo.mpr ((mem_upTo.mp h).trans hv)) ?_
  intro p _ hn
  have l := lt_of_not_ge fun h => hn (mem_upTo.mpr h)
  rw [parity_neg (sub_neg.mpr l),mul_zero]

#print axioms spread_int
#print axioms smooth_score
#print axioms full_integral
#print axioms parity_finite
end OrbArithmetic.Sharp
