import AxisGrowth
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Install
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Tents

/-!
Adapted from the local OrbitSchedule and AxisGrowth, following OpenAI math
Activation/High/Propagate.lean and ScheduleProof.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We keep the last pool separated. There is no period to cover.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real Topology NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High FieldTarget.AxisGrowth
open FieldTarget.OrbitSchedule (tail_charge)
open private first_pool eventually_log height_error tlog middle from OrbitSchedule
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private halfPair halfPair_injective boostBand from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate

variable {q d : ℕ} {P : ScaleParams} {wa wb : Nat.Primes → ℝ}

lemma base_of_density (s : Scale q P) (hd : 0 < d) (ha : Density d wa) : Base s d wa := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hd0 := one_pos.trans_le hd'
  have hm0 := one_pos.trans hm
  apply ha
  calc
    _ < (log q - 1 / (s.m : ℝ) ^ 3) / d := by
      rw [sub_div, sub_lt_sub_iff_left, div_div]
      exact one_div_lt_one_div_of_lt hm0 ((lt_self_pow₀ hm (by decide)).trans_le
        (le_mul_of_one_le_right (by positivity) hd'))
    _ ≤ _ := div_le_div_of_nonneg_right s.regL.core_length hd0.le

/-- Keep all the surviving cores as one band for the final readout. -/
lemma last_band {r : Radius} {cap : ℝ} {stage : Stage} {hist : Hist}
    {centers : Finset ℝ} (hp : Pool r cap stage hist centers) :
    ∃ B : Band, B.logLength = r.inner * centers.card ∧
      ∀ t ∈ B.carrier, ∃ b ∈ hist.flatten, t ∈ b.halfCore r := by
  refine ⟨boostBand hp, ?_, ?_⟩
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨_, hp.used z hz, ht⟩

theorem pool (C : ℝ) (D : ℕ) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P, ∀ {wa wb : Nat.Primes → ℝ}, Base s d wa → Density d wb →
      BandExcess s.b s.m q s.H s.core d wa →
      ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
        ∃ (hist : Hist) (B : Band),
          B.logLength = (radius P).inner * (s.m : ℝ)^(D+1) ∧
          (∀ t ∈ B.carrier, ∃ b ∈ hist.flatten, t ∈ b.halfCore (radius P)) ∧
          cost hist ≤ cost [] + δ := by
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
    hseed.eventually (ge_mem_nhds hδ'),
    htail.eventually (ge_mem_nhds hδ')] with s hl he h9 hc h₂ hgain hsmall hlast
  intro wa wb ha hb hex cost hstep
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hcard := s.regH.card_le.trans (hc.trans (by exact_mod_cast s.b_le_m : (s.b : ℝ) ≤ s.m))
  obtain ⟨cap, hist1, pool1, hcap, hp1, hn1, hc1⟩ :=
    first_pool s hstep hex (by linarith only [hl]) (by linarith only [he,h9]) hcard
  obtain ⟨gain, n, hg, he1, cheap, he2⟩ := h₂
  have hpos := (radius P).inner_pos
  have expand2 := regular s hp1 hcap ha hb hstep Stage.first_canBack hg
    (he1.trans (by gcongr))
  obtain ⟨hist2, pool2, hp2, hn2, hc2⟩ := expand2.pool (radius P) cap n
  have expand3 := regular s hp2 hcap ha hb hstep Stage.second_canBack hgain
    (by rwa [hn2])
  obtain ⟨hist3, centers3, hp3, hn3, hc3⟩ := expand3.pool (radius P) cap (s.m^(D+1))
  obtain ⟨B, hB, back⟩ := last_band hp3
  rw [hn3,Nat.cast_pow] at hB
  change cost hist3 ≤ cost hist2 + ↑(s.m ^ (D+1)) *
    (9 * exp (-(2 * (↑(D+2) : ℝ) * log s.m) / 2)) at hc3
  rw [Nat.cast_pow, tail_charge D hm] at hc3
  refine ⟨hist3, B, hB, back, ?_⟩
  have ha' : 1 / (s.b : ℝ)^39 ≤ δ/3 := hsmall
  have hb' : 8 / (s.m : ℝ) + 9 / s.m ≤ δ/3 := by
    rw [← add_div, show (8:ℝ)+9 = 17 by norm_num]
    exact hlast
  linarith only [hc3,hc2,hc1,cheap,ha',hb']

#print axioms pool
end OrbArithmetic
