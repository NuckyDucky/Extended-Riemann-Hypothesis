import TwoRates
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof
/- Adapted from openai/math Activation/High/ScheduleProof.lean
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, see UPSTREAM-LICENSE.txt.
   Use two rates, debit both copies, and reserve four extra units in each later stage. -/
noncomputable section
namespace Orbit23
open Real Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open private eventually_first eventually_middle eventually_last from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.ScheduleProof

lemma discount {x G : ℝ} (price : x * (9 * exp (-G/2)) ≤ 1) :
    x * (9 * exp (-(G+4)/2)) ≤ exp (-2) := by
  rw [show -(G+4)/2 = -G/2 + -2 by ring,exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le (by rwa [mul_assoc])

lemma cheap : 4 * exp (-2) < 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
  have t : 2 < exp 1 := by linarith [add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith

theorem schedule {q : ℕ} {P : ScaleParams} (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ s in Scale.large q P, ∀ wa wb, Density 6 wa → Density 3 wb →
      BandExcess s.b s.m q s.H s.core 6 wa →
      ∀ {cost : Hist → ℝ}, Step s wa wb (height s 6 C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ)^2 →
      ∃ hist, Covers (radius P) hist ell ∧
        2*cost hist ≤ 2*cost [] + (2 + 4*exp (-2)) := by
  have hd : 0 < (6:ℕ) := by decide
  filter_upwards [eventually_first C, eventually_middle C hd, eventually_last]
    with s h1 h2 h3
  intro wa wb ha hb hex cost hstep ell hell hlog
  have nn : 0 ≤ C * √(log s.m) := by positivity
  -- Stage 1, with surplus 8 log m.
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    seed s hstep hex h1.1 h1.2.1 h1.2.2
  -- Stage 2, with possibly smaller logarithmic surplus. Choose enough centers
  -- to bootstrap again to a surplus of 8 log m in Stage 3.
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h2
  have hr := (radius P).inner_pos
  have used : C * √(log s.m) + gain + 2 ≤ (radius P).inner * pool1.card / 6 :=
    he1.trans (by norm_num; gcongr)
  have expand2 := Orbit23.propagate s hp1 hcap hd ha hb hstep Stage.first_canBack
    (show 2 ≤ gain+4 by linarith) (by norm_num; linarith only [used,nn,hg])
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have expand3 := Orbit23.propagate s hp2 hcap hd ha hb hstep Stage.second_canBack
    (show 2 ≤ 8*log s.m+4 by linarith [h1.1]) (by
      rw [hn2]
      norm_num at he2 ⊢
      linarith only [he2,nn,h1.1])
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow]
    exact le_trans (by gcongr) h3.2
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos 3) mesh
  rw [Nat.cast_pow] at hc3
  refine ⟨hist3,cov,?_⟩
  linarith only [hc1,hc2,hc3,discount cheap,discount h3.1]

#print axioms schedule
#print axioms cheap
end Orbit23
