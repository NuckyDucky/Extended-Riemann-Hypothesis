import OrbitSchedule

/-!
# Recurrent windows can pay for their own continuation

Unlike the simultaneous seed, a sequence of first-stage batches can be
built on *any* cofinal set of windows. Their locations need not meet
prescribed congruence classes. Once sufficiently many are installed,
only a lower bound for the identity direction is needed.

The continuation step adapts OpenAI math, Activation/High/Propagate
and Repeat (0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace FieldTarget.AxisGrowth
open Real Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open private Pool.boost cutoff_small eventually_window from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open private Pool.enlarge from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat
open private empty carrier_empty primes_empty from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P} {C gain cap : ℝ}
  {wa wb : Nat.Primes → ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
  {cost : Hist → ℝ}

/-- The core pays at the indicated log centers, on the whole window. -/
def Recurs (s : Scale q P) (w : Nat.Primes → ℝ) (d : ℕ) (C gain : ℝ) : Prop :=
  ∃ᶠ z in atBot, ∀ x ∈ (Batch.mk .first z).window (radius P),
    height s d C + gain ≤ s.m * s.core.weight x w

theorem sparse (hstep : Step s wa wb (height s d C) cost)
    (hg : 2 ≤ gain) (h : Recurs s wa d C gain) (hist : Hist) :
    ∃ᶠ z : ℝ in atBot, cost ([⟨.first,z⟩] :: hist) ≤ cost hist + 9 * exp (-gain / 2) := by
  obtain ⟨U,_,hcost⟩ := hstep hist
  have cheap : ∀ᶠ z in atBot, exp z * U ≤ exp (-gain / 2) :=
    (tendsto_exp_atBot.mul_const U).eventually
      (ge_mem_nhds (by rw [zero_mul]; exact exp_pos _))
  have cut := eventually_window (cutoff_small s.core s.m) (radius P) .first
  unfold Recurs at h
  refine (h.and_eventually (cheap.and cut)).mono ?_
  intro z hz
  obtain ⟨henough,hcheap,hcut⟩ := hz
  have hsur : Surplus s wa wb (height s d C) hist [⟨.first,z⟩] empty gain (exp z) (exp z) := by
    refine ⟨hg,exp_pos _,exp_pos _,?_,by simp [carrier_empty],by simp [carrier_empty],?_,?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨le_rfl,le_rfl⟩
    · simp only [List.mem_singleton, forall_eq, primes_empty, Finset.notMem_empty, or_false]
      exact hcut
    · simp only [List.mem_singleton, forall_eq,
        show ∀ x, empty.weight x wb = 0 by simp [Band.weight,primes_empty], add_zero]
      exact henough
  refine (hcost hsur).trans ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  linarith only [hcheap]

theorem gather (hstep : Step s wa wb (height s d C) cost)
    (hg : 2 ≤ gain) (h : Recurs s wa d C gain) (cap : ℝ) (n : ℕ) :
    ∃ hist centers, Pool (radius P) cap .first hist centers ∧ centers.card = n ∧
      cost hist ≤ cost [] + n * (9 * exp (-gain / 2)) := by
  induction n with
  | zero => exact ⟨[], ∅, ⟨by simp,by simp,by simp⟩, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨hist,centers,hp,hn,hc⟩ := ih
    obtain ⟨z,hz,hnew,hp'⟩ := ((sparse hstep hg h hist).and_eventually (Pool.enlarge hp)).exists
    refine ⟨_,_,hp',by rw [Finset.card_insert_of_notMem hnew,hn],hz.trans ?_⟩
    rw [Nat.cast_succ]
    linarith only [hc]

theorem grow (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (supply : ∀ B : Band, B.logLength = (radius P).inner * centers.card →
      ∀ᶠ x in 𝓝[>] (0 : ℝ), height s d C + gain ≤
        s.m * s.core.weight x wa + B.weight x wb) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  intro hist' hsub
  obtain ⟨U, _, hcost⟩ := hstep hist'
  have hp' : Pool (radius P) cap stage hist' centers :=
    ⟨hp.apart, hp.bound, fun z hz => hsub (hp.used z hz)⟩
  obtain ⟨B, hlen, hB⟩ := Pool.boost hp' hnext
  have dis : Disjoint s.core.carrier B.carrier :=
    Set.disjoint_left.mpr fun t ht ht' =>
      ((hB t ht').1.trans_lt hcap).not_ge (s.regL.subset (s.regL.core_subset ht)).1
  have good := (supply B hlen).and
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

/-- A single lower bound on the core suffices during the regular growth phase. -/
def Base (s : Scale q P) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ᶠ x in 𝓝[>] (0 : ℝ), log q / d - 1 / s.m ≤ s.core.weight x w

theorem regular (s : Scale q P)
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (ha : Base s d wa) (hb : Density d wb)
    (hstep : Step s wa wb (height s d C) cost)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C * √(log s.m) + gain + 2 ≤ (radius P).inner * centers.card / d) :
    Grow cost hist stage' (9 * exp (-gain / 2)) := by
  apply grow s hp hcap hstep hnext hg
  intro B hlen
  rw [← hlen] at hh
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  filter_upwards [ha, hb B (B.logLength / d - 1) (by linarith)] with x hxa hxb
  have hxa' := mul_le_mul_of_nonneg_left hxa hm.le
  rw [mul_sub, mul_one_div_cancel hm.ne'] at hxa'
  unfold height
  linarith only [hxa',hxb,hh]

end FieldTarget.AxisGrowth

#print axioms FieldTarget.AxisGrowth.sparse
#print axioms FieldTarget.AxisGrowth.gather
#print axioms FieldTarget.AxisGrowth.grow
#print axioms FieldTarget.AxisGrowth.regular
