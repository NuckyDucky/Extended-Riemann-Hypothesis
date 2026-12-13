/-
The high sensor interfaces and three-stage construction follow OpenAI math,
Activation/High/Seed.lean and ScheduleProof.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We track the decaying seed cost and allow any fixed polynomial period bound.
-/
import Batteries.Tactic.OpenPrivate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate

noncomputable section
namespace FieldTarget.OrbitSchedule
open Filter Real Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open private hi hi_pos m_ge small count seedBlock seed_pool seed_surplus ratio from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

variable {q : ℕ} {P : ScaleParams}

/-- The cost of the existing history in the first step is exactly b⁻³⁹. -/
theorem first_charge (s : Scale q P) :
    (s.b / s.X) * budget s = 1 / (s.b : ℝ)^39 := by
  have hb : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  rw [budget, s.X_eq]
  field_simp

private theorem first_pool (s : Scale q P) {wa wb : Nat.Primes → ℝ} {d : ℕ} {C : ℝ}
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (hex : BandExcess s.b s.m q s.H s.core d wa)
    (hg : 2 ≤ 8 * log s.m) (hh : C * √(log s.m) + 8 * log s.m ≤ s.b)
    (hc : (s.H.card : ℝ) ≤ s.m) :
    ∃ cap hist pool, exp cap < 1 / s.b ∧ Pool (radius P) cap .first hist pool ∧
      P.c * log s.m ≤ pool.card ∧
      cost hist ≤ cost [] + 1 / (s.b : ℝ)^39 + 8 / s.m := by
  refine ⟨_, _, _, ?_, seed_pool s, by rw [count]; exact s.regH.le_card, ?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U, hU, hcost⟩ := hstep []
  refine (hcost (seed_surplus s hex hg hh)).trans ?_
  rw [ratio, show (seedBlock s).length = s.H.card by simp [seedBlock, count]]
  have hold := (mul_le_mul_of_nonneg_left (hU rfl) (hi_pos s).le).trans_eq (first_charge s)
  refine add_le_add (add_le_add le_rfl hold) ?_
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ)^2 := by gcongr
    _ = 8 / s.m := by
      rw [show -(8 * log s.m)/2 = -(↑(4 : ℕ) * log s.m) by push_cast; ring]
      rw [exp_neg, exp_nat_mul, exp_log hm]
      field_simp

private theorem eventually_log (D : ℝ) :
    ∀ᶠ s in Scale.large q P, D * log s.m ≤ s.b := by
  have ev := (isLittleO_log_id_atTop.const_mul_left (D * P.J)).bound one_pos
  filter_upwards [Scale.tendsto_b_real.eventually ev] with s hs
  rw [s.m_eq, Nat.cast_pow, log_pow, ← mul_assoc]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hs

private theorem height_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, C * √z + 2 ≤ ε * z := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_sqrt_atTop.const_mul_atTop hε).eventually
    (eventually_ge_atTop (C + 2))] with z hz he
  calc
    _ ≤ (C + 2) * √z := by linarith [one_le_sqrt.mpr hz]
    _ ≤ ε * √z * √z := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (zero_le_one.trans hz)]

private theorem tlog : Tendsto (fun s => log s.m) (Scale.large q P) atTop :=
  tendsto_log_atTop.comp Scale.tendsto_m_real

private theorem middle_cost {A ε δ : ℝ} (hA : 0 < A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop, (⌈A * z⌉₊ : ℝ) * (9 * exp (-(ε * z) / 2)) ≤ δ := by
  have ev : Tendsto (fun x => 18 * (A + 1) / ε * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (18 * (A + 1) / ε)
  have tg : Tendsto (fun z => ε * z / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hε).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (ev.comp tg).eventually (ge_mem_nhds hδ)] with z hz h
  have hzpos := one_pos.trans_le hz
  calc
    _ ≤ ((A + 1) * z) * (9 * exp (-(ε * z) / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.ceil_lt_add_one (mul_pos hA hzpos).le]
    _ = 18 * (A + 1) / ε * ((ε * z / 2) * exp (-(ε * z / 2))) := by rw [neg_div]; field_simp; ring
    _ ≤ _ := h

private theorem middle (C R : ℝ) (hR : 0 < R) {d : ℕ} (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P, ∃ (gain : ℝ) (n : ℕ),
      2 ≤ gain ∧
      C * √(log s.m) + gain + 2 ≤ (radius P).inner * (P.c * log s.m) / d ∧
      (n : ℝ) * (9 * exp (-gain / 2)) ≤ δ ∧
      C * √(log s.m) + R * log s.m + 2 ≤ (radius P).inner * n / d := by
  let ε := (radius P).inner * P.c / d / 2
  let A := (R + 1) * d / (radius P).inner
  have hr := (radius P).inner_pos
  have hc := P.c_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := by unfold ε; positivity
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [tlog.eventually (height_error C hε),
    tlog.eventually (height_error C one_pos),
    (tlog.const_mul_atTop hε).eventually (eventually_ge_atTop 2),
    tlog.eventually (middle_cost hA hε hδ)] with s he he' hg hm
  refine ⟨_, _, hg, ?_, hm, ?_⟩
  · calc
      _ ≤ 2 * (ε * log s.m) := by linarith only [he]
      _ = _ := by unfold ε; ring
  · calc
      _ ≤ (R + 1) * log s.m := by linarith only [he']
      _ = (radius P).inner * (A * log s.m) / d := by unfold A; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _

/-- A last stage with m^(D+1) centers costs exactly 9/m in the step estimate. -/
theorem tail_charge (D : ℕ) {m : ℝ} (hm : 0 < m) :
    m ^ (D+1) * (9 * exp (-(2 * (↑(D+2) : ℝ) * log m) / 2)) = 9 / m := by
  rw [show -(2 * (↑(D+2) : ℝ) * log m) / 2 = -((↑(D+2) : ℝ) * log m) by ring]
  rw [exp_neg, exp_nat_mul, exp_log hm, pow_succ _ (D+1)]
  field_simp

/-- Uniform cost bound for all periods in the expanded range. -/
def Wide (s : Scale q P) (d D : ℕ) (C A δ : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ A * (s.m : ℝ) ^ D →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + δ

/-- Every fixed polynomial bound on log-period is covered, at an arbitrarily
small positive incremental cost, uniformly in all data at large scales. -/
theorem wide (C A : ℝ) (D : ℕ) {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P, Wide s d D C A δ := by
  let R : ℝ := 2 * (↑(D+2) : ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hδ' : 0 < δ / 3 := by positivity
  have hseed : Tendsto (fun s => 1 / (s.b : ℝ)^39) (Scale.large q P) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp
      Scale.tendsto_b_real)
  have htail : Tendsto (fun s => 17 / (s.m : ℝ)) (Scale.large q P) (𝓝 0) :=
    tendsto_const_nhds.div_atTop Scale.tendsto_m_real
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error C one_pos), eventually_log 9, eventually_log (P.c⁻¹),
    middle C R hr hd hδ', (tlog.const_mul_atTop hr).eventually (eventually_ge_atTop 2),
    (Scale.tendsto_m_real.const_mul_atTop (radius P).inner_pos).eventually
      (eventually_ge_atTop A), hseed.eventually (ge_mem_nhds hδ'),
    htail.eventually (ge_mem_nhds hδ')] with s hl he h9 hc h₂ hgain hmesh hsmall hlast
  intro wa wb ha hb hex cost hstep ell hell hlog
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hcard := s.regH.card_le.trans (hc.trans (by exact_mod_cast s.b_le_m : (s.b : ℝ) ≤ s.m))
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    first_pool s hstep hex (by linarith only [hl]) (by linarith only [he,h9]) hcard
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h₂
  have hpos := (radius P).inner_pos
  have expand2 := hp1.propagate s hcap hd ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have expand3 := hp2.propagate s hcap hd ha hb hstep Stage.second_canBack hgain
    (by rwa [hn2])
  have mesh : log ell / ↑(s.m ^ (D+1)) ≤ (radius P).inner := by
    rw [Nat.cast_pow, div_le_iff₀ (pow_pos hm _), pow_succ]
    refine hlog.trans ?_
    have hAm : A ≤ (radius P).inner * s.m := hmesh
    exact (mul_le_mul_of_nonneg_right hAm (pow_pos hm D).le).trans_eq (by ring)
  obtain ⟨hist3, cov, hc3⟩ :=
    expand3.covers (radius P) hell (pow_pos s.m_pos (D+1)) mesh
  change cost hist3 ≤ cost hist2 + ↑(s.m ^ (D+1)) *
    (9 * exp (-(2 * (↑(D+2) : ℝ) * log s.m) / 2)) at hc3
  rw [Nat.cast_pow, tail_charge D hm] at hc3
  refine ⟨hist3, cov, ?_⟩
  have ha' : 1 / (s.b : ℝ)^39 ≤ δ/3 := hsmall
  have hb' : 8 / (s.m : ℝ) + 9 / s.m ≤ δ/3 := by
    rw [← add_div, show (8:ℝ)+9 = 17 by norm_num]
    exact hlast
  linarith only [hc3,hc2,hc1,cheap,ha',hb']

/-- Recover the fixed cost and period required by the original high sensors. -/
theorem schedules (C : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, Schedules s d C :=
  wide C 2 2 hd (by norm_num : (0:ℝ) < 3)

end FieldTarget.OrbitSchedule

#print axioms FieldTarget.OrbitSchedule.first_charge
#print axioms FieldTarget.OrbitSchedule.tail_charge
#print axioms FieldTarget.OrbitSchedule.wide
#print axioms FieldTarget.OrbitSchedule.schedules
