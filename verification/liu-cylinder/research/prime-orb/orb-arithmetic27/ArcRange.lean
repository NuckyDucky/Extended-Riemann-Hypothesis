import ArcFactor
import ArcLoss

/-! ## Restoring all of L on an exponentially long range of arguments -/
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
variable {q : ℕ} {P : ScaleParams}

def domain (s : Scale q P) (U : ℝ) := {z : ℝ | s.b / U ≤ exp z ∧ exp z ≤ s.b / s.X}

def gapSet (s : Scale q P) (w : Nat.Primes → ℝ) (U : ℝ) :=
  {z ∈ domain s U | 1/(s.m:ℝ) ≤ s.L.weight (exp z) w - s.core.weight (exp z) w}

lemma actual_range {s : Scale q P} {x : ℝ} (hx : 0 < x)
    (p : Nat.Primes) (hp : p ∈ s.L.primes x) :
    1 / (p.val:ℝ) ≤ s.b*x ∧ (p.val:ℝ) ≤ s.b/x := by
  obtain ⟨l,h⟩ := s.regL.subset (s.L.mem_primes.mp hp)
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [div_le_iff₀ hb] at l
  rw [div_le_iff₀ (by exact_mod_cast p.property.pos : 0 < (p.val:ℝ)),le_div_iff₀ hx]
  constructor <;> linarith only [l,h]

theorem finite_gap (s : Scale q P) (w : Nat.Primes → ℝ) (hw : ∀ p, w p ≤ log p.val / p.val)
    {U : ℝ} (hu : 1 ≤ U) :
    volume (gapSet s w U) ≤ ENNReal.ofReal (2*log U/(s.m:ℝ)^2) := by
  let S : Finset Nat.Primes := (Finset.range (⌊U⌋₊+1)).subtype Nat.Prime
  have hS (p : Nat.Primes) : p ∈ S ↔ (p.val:ℝ) ≤ U := by
    change (p : {t : ℕ // Nat.Prime t}) ∈ (Finset.range (⌊U⌋₊+1)).subtype Nat.Prime ↔ _
    exact Finset.mem_subtype.trans (Finset.mem_range.trans
      (Nat.lt_succ_iff.trans (Nat.le_floor_iff (zero_le_one.trans hu))))
  have cov : ∀ z ∈ domain s U, s.L.primes (exp z) ⊆ S := by
    intro z hz p hp
    apply (hS p).mpr
    refine (actual_range (s := s) (exp_pos _) p hp).2.trans ?_
    rw [div_le_iff₀ (exp_pos _),mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le hu)).mp hz.1
  have tot := prime_budget hu S (fun p hp => (hS p).mp hp)
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  refine (trim_volume s w hw S _ cov).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ s.m * (2*log U) * (1/(s.m:ℝ)^3) := by gcongr
    _ = _ := by field_simp

theorem long_gap (s : Scale q P) (w : Nat.Primes → ℝ) (hw : ∀ p, w p ≤ log p.val / p.val) :
    volume (gapSet s w (exp ((s.m:ℝ)^2))) ≤ ENNReal.ofReal 2 := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have le := finite_gap s w hw (one_le_exp (sq_nonneg (s.m:ℝ)))
  rwa [log_exp,mul_div_cancel_right₀ _ (by positivity : (s.m:ℝ)^2 ≠ 0)] at le

#print axioms finite_gap
#print axioms long_gap
end OrbArithmetic.Points
