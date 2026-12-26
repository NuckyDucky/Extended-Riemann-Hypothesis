import SchedulePair
import OrbitSchedule
/- The small first charge is from FieldTarget.OrbitSchedule. The growth and
   grid arguments use OpenAI math High/Repeat and High/ScheduleProof, Apache-2.0.
   See Orbit.md for provenance and scope. -/
noncomputable section
namespace Orbit23
open Real Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open private eventually_first eventually_log eventually_height_error eventually_middle_cost from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof
open private first_pool from OrbitSchedule

variable {q : ℕ} {P : ScaleParams}
def delta (P : ScaleParams) := (radius P).inner * P.c / 16
def stock (s : Scale q P) := exp (delta P * log s.m)
def startup (s : Scale q P) := 2 / (s.b : ℝ)^39 + 16 / s.m + 36 / stock s
def late (s : Scale q P) (ell : ℝ) :=
  18 * (⌈log ell / (radius P).inner⌉₊ : ℝ) / (s.m : ℝ)^8 *
    exp (-((radius P).inner * stock s) / 12)

lemma delta_pos (P : ScaleParams) : 0 < delta P :=
  div_pos (mul_pos (radius P).inner_pos P.c_pos) (by norm_num)

lemma middle_bill {u : ℝ} (hu : 0 ≤ u) :
    (⌈exp u⌉₊ : ℝ) * (9 * exp (-(4*u)/2)) ≤ 18 / exp u := by
  have h := Nat.ceil_lt_add_one (exp_pos u).le
  calc
    _ ≤ (2 * exp u) * (9 * exp (-(4*u)/2)) := by
      gcongr
      linarith [one_le_exp hu]
    _ = _ := by
      rw [show -(4*u)/2 = -(u+u) by ring,exp_neg,exp_add]
      field_simp
      <;> ring

lemma grid {r : Radius} {base : Hist} {cost : Hist → ℝ} {stage : Stage}
    {m M : ℝ} (hm : 0 < m)
    (grow : Grow cost base stage (9 * exp (-(r.inner*M/6 + 16*log m)/2)))
    {ell : ℝ} (he : 1 < ell) :
    ∃ hist, Covers r hist ell ∧ 2*cost hist ≤ 2*cost base +
      18 * (⌈log ell / r.inner⌉₊ : ℝ) / m^8 * exp (-(r.inner*M)/12) := by
  have hr := r.inner_pos
  have pos := div_pos (log_pos he) hr
  have hn := Nat.ceil_pos.mpr pos
  have mesh : log ell / (⌈log ell / r.inner⌉₊ : ℝ) ≤ r.inner := by
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (⌈log ell / r.inner⌉₊ : ℝ)),mul_comm]
    exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  obtain ⟨t,cov,bill⟩ := grow.covers r he hn mesh
  refine ⟨t,cov,(mul_le_mul_of_nonneg_left bill (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_⟩
  rw [show -(r.inner*M/6 + 16*log m)/2 = -(r.inner*M)/12 + -((↑(8:ℕ):ℝ)*log m)
        by push_cast; ring, exp_add,exp_neg ((↑(8:ℕ):ℝ)*log m),exp_natCast_mul,exp_log hm]
  ring

lemma late_bound (s : Scale q P) {ell : ℝ} (he : 1 < ell)
    (hl : log ell ≤ 2*(s.m : ℝ)^2) :
    late s ell ≤ (36 / (radius P).inner / (s.m:ℝ)^6 + 18 / (s.m:ℝ)^8) *
      exp (-((radius P).inner * stock s) / 12) := by
  have hr := (radius P).inner_pos
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hc := Nat.ceil_lt_add_one (div_pos (log_pos he) hr).le
  unfold late
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  calc
    _ ≤ 18 * (2*(s.m:ℝ)^2/(radius P).inner+1) / (s.m:ℝ)^8 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left (hc.le.trans _) (by norm_num)
      gcongr
    _ = _ := by field_simp; ring

#print axioms grid
#print axioms late_bound
end Orbit23
