import ArcCover
import ArcReceiver

/-!
## Seeding every output with an exceptional set of large log volume

The measure is of the set of high points themselves. They need not
contain an interval of any prescribed width.
-/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

def lengthNeeded (d : ℕ) (E τ : ℝ) := (E + ask d 0 τ + 2) * d
def offset (d : ℕ) (E τ : ℝ) := E + 1 + τ + log (8000 * (lengthNeeded d E τ + 1))
def spike (s : Scale q sa) (d : ℕ) (w : Nat.Primes → ℝ) (F : ℝ) :=
  {z | HighPoint s d w F z}

lemma lengthNeeded_pos {d : ℕ} {E τ : ℝ} (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    0 < lengthNeeded d E τ := by
  unfold lengthNeeded ask
  positivity

lemma offset_pos {d : ℕ} {E τ : ℝ} (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    0 < offset d E τ := by
  have h := lengthNeeded_pos hd he ht
  unfold offset
  have := log_nonneg (show 1 ≤ 8000 * (lengthNeeded d E τ + 1) by linarith)
  positivity

lemma toll {d C : ℕ} {m E τ : ℝ} (hm : 100 ≤ m)
    (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    E + reserve (number (fineRadius C m hm) d E τ) τ ≤ offset d E τ + 2*depth C m := by
  let r := fineRadius C m hm
  let k := lengthNeeded d E τ
  have hk : 0 < k := lengthNeeded_pos hd he ht
  have hr := r.inner_pos
  have cmp : 8 * (k/r.inner+1) ≤ 8 * (k+1)/r.inner := by
    rw [mul_add,← mul_div_assoc,le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [r.inner_small]
  have pay := log_le_log (by positivity) cmp
  rw [log_div (by positivity) hr.ne'] at pay
  have eq : log r.inner = -2*depth C m - log 1000 := by
    change log (exp (-(depth C m))^2 / 1000) = _
    rw [log_div (by positivity) (by norm_num),log_pow,log_exp]
    push_cast
    ring
  have split : log (8000*(k+1)) = log (8*(k+1)) + log 1000 := by
    rw [← log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  change E + (1 + τ + log (8*(k/r.inner+1))) ≤ E+1+τ+log (8000*(k+1))+2*depth C m
  linarith only [pay,eq,split]

theorem of_mass {s : Scale q sa} {d C : ℕ} {w : Nat.Primes → ℝ} {E τ F : ℝ}
    (hm : 100 ≤ (s.m:ℝ)) (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ)
    (hf : offset d E τ + 2*depth C s.m ≤ F)
    (big : ENNReal.ofReal (4*lengthNeeded d E τ) ≤ volume (spike s d w F)) :
    let r := fineRadius C s.m hm
    Packed r s d w (E+reserve (number r d E τ) τ) (number r d E τ) := by
  intro r
  let N := number r d E τ
  have h : ∃ Z, Separated (spike s d w F) r.inner Z ∧ N ≤ (Z.card:ℝ) := by
    by_contra! none
    have small := packing_volume (spike s d w F) r.inner_pos none
    have eq : 4*r.inner*N = 4*lengthNeeded d E τ := by
      change 4*r.inner*(lengthNeeded d E τ / r.inner) = _
      rw [mul_assoc,mul_div_cancel₀ _ r.inner_pos.ne']
    rw [eq] at small
    exact small.not_ge big
  obtain ⟨Z,⟨good,far⟩,hz⟩ := h
  refine ⟨Z,hz,fun z h => ⟨(good z h).1,?_⟩,far⟩
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((toll hm hd he ht).trans hf) (Nat.cast_nonneg _))) (good z h).2

#print axioms toll
#print axioms of_mass
end OrbArithmetic.Points
