import TwoRates
import LateGrid
/- Adapted from TwoRates and OpenAI math Activation/High/Propagate,
Seed and ScheduleProof, Apache-2.0. No prime excess. Select the number
of supporting centers backwards from the desired total cost. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation High Primes Real Filter Topology
open private cutoff_small eventually_window from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open private enough_small from TwoRates
open private eventually_last from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof
variable {q : ℕ} {P : ScaleParams} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}

theorem direct (s : Scale q P) (ha : Density 6 wa) (hb : Density 6 wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s 6 C) cost)
    (hg : 2 ≤ gain) (hh : C * √(log s.m) + gain + 2 ≤ 0) :
    Grow cost [] .first (9 * exp (-gain / 2)) := by
  intro hist' _
  obtain ⟨U,_,hcost⟩ := hstep hist'
  let B : Band := ⟨∅,by simp,by simp,by simp⟩
  have dis : Disjoint s.core.carrier B.carrier := by simp [B,Band.carrier]
  have good := (enough_small s B (by decide : 0 < (6:ℕ)) ha hb (by simpa [B,Band.logLength] using hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) Stage.first, cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s 6 C) hist' [⟨Stage.first, z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · simp [B,Band.carrier]
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]



def ask (ε : ℝ) (n : ℕ) := 2 + 2 * log (1 + 9*(n:ℝ)/ε)
def back (r : Radius) (ε : ℝ) (n : ℕ) := ⌈6 * ask ε n / r.inner⌉₊
def reserve (P : ScaleParams) (ε : ℝ) (m : ℕ) :=
  ask ε (back (radius P) ε (back (radius P) ε (m^3))) + 2

lemma ask_ge {ε : ℝ} (ep : 0 < ε) (n : ℕ) : 2 ≤ ask ε n := by
  unfold ask
  have := log_nonneg (show (1:ℝ) ≤ 1 + 9*(n:ℝ)/ε by
    exact le_add_of_nonneg_right (by positivity))
  linarith

lemma ask_paid {ε : ℝ} (ep : 0 < ε) (n : ℕ) :
    n * (9 * exp (-ask ε n / 2)) ≤ ε := by
  let x := 1 + 9*(n:ℝ)/ε
  have hp : 0 < x := by unfold x; positivity
  have le : -ask ε n / 2 ≤ -log x := by unfold ask x; linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr le) (by norm_num : (0:ℝ) ≤ 9)) (Nat.cast_nonneg n)).trans ?_
  rw [exp_neg,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hp]
  unfold x
  rw [mul_add,mul_one,mul_div_cancel₀ _ ep.ne']
  linarith

lemma backed_cost (r : Radius) (ε : ℝ) (n : ℕ) :
    ask ε n ≤ r.inner * back r ε n / 6 := by
  have b := (div_le_iff₀ r.inner_pos).mp (Nat.le_ceil (6*ask ε n/r.inner))
  unfold back
  linarith

theorem reverse_schedule {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ s in Scale.large q P, ∀ a b, Density 6 a → Density 6 b →
    ∀ {h : ℝ} {cost : Hist → ℝ}, Step s a b h cost →
    h + reserve P ε s.m ≤ (s.m:ℝ) * (log q / 6) →
    ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2*(s.m:ℝ)^2 →
    ∃ t, Covers (radius P) t ell ∧ cost t ≤ cost [] + 3*ε := by
  filter_upwards [eventually_last] with s hl
  intro a b ha hb h cost step slack ell he le
  let r := radius P
  let k := s.m^3
  let j := back r ε k
  let i := back r ε j
  let t := (h - s.m*(log q / 6)) / √(log s.m)
  have pos := sqrt_pos_of_pos (log_pos (show 1 < (s.m:ℝ) by exact_mod_cast s.m_ge))
  have eq : t * √(log s.m) = h - s.m*(log q / 6) := div_mul_cancel₀ _ pos.ne'
  have ht : height s 6 t = h := by unfold height; norm_num; linarith only [eq]
  rw [← ht] at step
  change h + (ask ε i + 2) ≤ _ at slack
  have small : t * √(log s.m) + 2 ≤ 0 := by linarith only [eq,slack,ask_ge ep i]
  have grow := direct s ha hb step (ask_ge ep i) (by linarith only [eq,slack])
  have bp : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  let cap := log (1/(s.b:ℝ)) - 1
  have hc : exp cap < 1/(s.b:ℝ) := (lt_log_iff_exp_lt (by positivity)).mp (by unfold cap; linarith)
  obtain ⟨u,us,pu,nu,cu⟩ := grow.pool r cap i
  have g2 := Orbit23.propagate s pu hc (by decide) ha hb step Stage.first_canBack
    (ask_ge ep j) (by rw [nu]; norm_num; linarith only [small,backed_cost r ε j])
  obtain ⟨v,vs,pv,nv,cv⟩ := g2.pool r cap j
  have g3 := Orbit23.propagate s pv hc (by decide) ha hb step Stage.second_canBack
    (ask_ge ep k) (by rw [nv]; norm_num; linarith only [small,backed_cost r ε k])
  obtain ⟨w,cov,cw⟩ := g3.covers r he (pow_pos s.m_pos 3)
    (by rw [Nat.cast_pow]; exact (div_le_div_of_nonneg_right le (by positivity)).trans hl.2)
  refine ⟨w,cov,?_⟩
  have u1 : cost u ≤ cost [] + ε := cu.trans (add_le_add le_rfl (ask_paid ep i))
  have u2 : cost v ≤ cost u + ε := cv.trans (add_le_add le_rfl (ask_paid ep j))
  have u3 : cost w ≤ cost v + ε := cw.trans (add_le_add le_rfl (ask_paid ep k))
  linarith only [u1,u2,u3]

#print axioms reverse_schedule
end Orbit23
