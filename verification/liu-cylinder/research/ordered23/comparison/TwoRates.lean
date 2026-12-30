import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
/- Modified from OpenAI math Activation/High/Propagate.lean (Apache-2.0,
   25d68c071b4859f800ddbe07a3d51f37830104d2, see UPSTREAM-LICENSE.txt).
   Allow different denominators on seed and later backing. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Primes
open scoped Classical

open Real Filter Topology
open private Pool.boost cutoff_small eventually_window from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate

variable {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}

variable {d e : ℕ} {C gain : ℝ} {wa wb : Nat.Primes → ℝ}

private lemma enough_small (s : Scale q P) (B : Band)
    (hd : 0 < d) (ha : Density d wa) (hb : Density e wb)
    (hh : C * √(log s.m) + gain + 2 ≤ B.logLength / e) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
      s.m * s.core.weight x wa + B.weight x wb := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  have hcore : log q / d - 1 / s.m < s.core.logLength / d := calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le
  filter_upwards [ha _ _ hcore, hb B (B.logLength / e - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm0.le
  rw [mul_sub, mul_one_div_cancel hm0.ne'] at hxa'
  unfold height
  linarith

/-- A batch of the next stage can be added cheaply given enough half-cores.
Thus the one-by-one `Grow` lemmas apply with cost increment `9 * exp(-gain/2)`. -/
theorem propagate (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (hd : 0 < d) (ha : Density d wa) (hb : Density e wb)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / e) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  -- The boost band and the two weight lower bounds are fixed before sending
  -- the center of the new batch toward minus infinity.
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := Pool.boost hp' hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (enough_small s B hd ha hb (by rw [hlen]; exact hh)).and
    ((cutoff_small s.core s.m).and (cutoff_small B s.m))
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  filter_upwards [eventually_window good (radius P) stage', cheap] with z hz hcheap
  have hsur : Surplus s wa wb (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, dis, ?_, ?_, ?_⟩ <;>
      simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · exact fun t ht => (hB t ht).2
    · intro x hx p hp
      exact hp.elim ((hz x hx).2.1 p) ((hz x hx).2.2 p)
    · exact fun x hx => (hz x hx).1
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]


theorem paired_cheaper {r N G : ℝ} (large : 12 * log 2 < r*N) :
    2*(9*exp (-(G+r*N/6)/2)) < 9*exp (-G/2) := by
  have h : 2*exp (-(G+r*N/6)/2) < exp (-G/2) := by
    conv_lhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
    rw [← exp_add,exp_lt_exp]
    linarith
  linarith

#print axioms propagate
#print axioms paired_cheaper
end Orbit23
