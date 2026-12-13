import AxisGrowth
import AxisBarrier

/-!
# Two obstructions to excess in one direction

A fixed positive gain recurring near zero suffices to build a first pool
of m³ disjoint windows, regardless of their spacing or regularity.
Its identity contributions then pay for a second pool covering the period.
For the smaller gain b/m on a regular band we use three stages and the
lower bound just on the core being tested.

The three-stage estimate uses the project OrbitSchedule and the schedule
interface of OpenAI math, Activation/High, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisGrowth
open Filter Real Topology AxisBarrier
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open OrbitSchedule (tail_charge)
open private first_pool eventually_log height_error tlog middle from OrbitSchedule

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P} {C A : ℝ}
  {wa wb : Nat.Primes → ℝ}

/-- A recurring log window must be tested at every dilation in the window. -/
def Repeated (s : Scale q P) (w : Nat.Primes → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ᶠ z in atBot, ∀ x ∈ (Batch.mk .first z).window (radius P),
    log q / d + ε ≤ s.core.weight x w

theorem impossible (hlock : Locked s wa wb d C A)
    (hpos : ∀ p, 0 ≤ wa p) (hid : Density d wb)
    (hg : 2 ≤ 8 * log s.m)
    (hgrow : height s d C + 8 * log s.m + 1 ≤ (radius P).inner * (s.m : ℝ)^3 / d)
    (hmesh : A ≤ (radius P).inner * s.m)
    (hcost : 18 / (s.m : ℝ) ≤ 1) :
    ¬ Recurs s wa d C (8 * log s.m) := by
  intro h
  obtain ⟨cost,step,ell,he,hlog,large⟩ := hlock
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hcap : exp (log (1 / (s.b:ℝ)) - 1) < 1 / s.b :=
    (lt_log_iff_exp_lt (one_div_pos.mpr (by exact_mod_cast s.b_pos))).mp (by linarith)
  obtain ⟨hist,Z,hZ,hn,hfee⟩ := gather step hg h (log (1 / (s.b:ℝ)) - 1) (s.m^3)
  have next := grow s hZ hcap step Stage.first_canBack hg (by
    intro B hB
    rw [hn,Nat.cast_pow] at hB
    have hlen : height s d C + 8 * log s.m < B.logLength / d := by
      rw [hB]
      exact (lt_add_one _).trans_le hgrow
    filter_upwards [hid B _ hlen] with x hx
    exact hx.trans (le_add_of_nonneg_left (mul_nonneg hm.le
      (Finset.sum_nonneg fun p _ => hpos p))))
  have mesh : log ell / ↑(s.m ^ 3) ≤ (radius P).inner := by
    rw [Nat.cast_pow, div_le_iff₀ (pow_pos hm _)]
    exact hlog.trans ((mul_le_mul_of_nonneg_right hmesh (sq_nonneg _)).trans_eq (by ring))
  obtain ⟨last,covers,hfee'⟩ := next.covers (radius P) he (pow_pos s.m_pos 3) mesh
  have paid : ↑(s.m ^ 3) * (9 * exp (-(8 * log s.m) / 2)) = 9 / s.m := by
    rw [Nat.cast_pow]
    have h := tail_charge 2 hm
    norm_num at h
    exact h
  rw [paid] at hfee hfee'
  have total : 9 / (s.m:ℝ) + 9 / s.m ≤ 1 := by
    rw [← add_div,show (9:ℝ)+9=18 by norm_num]
    exact hcost
  exact (large last covers).not_ge (by linarith only [hfee,hfee',total])

/-- No distribution input for the direction wa. The threshold for
recurrence may be arbitrarily small, but is fixed as m tends to infinity. -/
theorem prevent (C A : ℝ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large q P, ∀ {wa wb : Nat.Primes → ℝ}, Locked s wa wb d C A →
      (∀ p, 0 ≤ wa p) → Density d wb → ¬ Repeated s wa d ε := by
  have hprice : ∀ᶠ m : ℝ in atTop, 9 * log m ≤ ε * m := by
    filter_upwards [eventually_ge_atTop 0,
      (isLittleO_log_id_atTop.const_mul_left (9:ℝ)).bound hε] with m hm hx
    simpa [Real.norm_eq_abs,abs_of_nonneg hm] using (le_abs_self _).trans hx
  have hinner := (radius P).inner_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (Scale.tendsto_m_real (q := q) (P := P))
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error C one_pos), Scale.tendsto_m_real.eventually hprice,
    Scale.tendsto_m_real.eventually (eventually_ge_atTop 18),
    (Scale.tendsto_m_real.const_mul_atTop hinner).eventually (eventually_ge_atTop A),
    (hv.const_mul_atTop hinner).eventually
      (eventually_ge_atTop ((log q / d + ε) * d))] with s hl he hp hm0 hmesh hbig
  intro wa wb hlock hw hid hx
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have fee : C * √(log s.m) + 8 * log s.m + 1 ≤ ε * s.m := by
    linarith only [he,hp]
  have grow : height s d C + 8 * log s.m + 1 ≤ (radius P).inner * (s.m:ℝ)^3 / d := by
    refine le_trans (b := (s.m:ℝ) * (log q / d + ε)) ?_ ?_
    · unfold height
      linarith only [fee]
    rw [le_div_iff₀ hd']
    change (log q / d + ε) * d ≤ (radius P).inner * (s.m:ℝ)^2 at hbig
    exact le_trans (by exact le_of_eq (by ring) : (s.m:ℝ) * (log q / d + ε) * d ≤
      (s.m:ℝ) * ((log q / d + ε) * d))
      ((mul_le_mul_of_nonneg_left hbig hm.le).trans_eq (by ring))
  apply impossible hlock hw hid (by linarith only [hl]) grow hmesh
    (by rw [div_le_iff₀ hm,one_mul]; exact hm0)
  unfold Repeated at hx
  exact hx.mono fun z hz x hmem => by
    unfold height
    linarith only [fee,mul_le_mul_of_nonneg_left (hz x hmem) hm.le]

theorem prevent_regular (C A : ℝ) (hd : 0 < d) :
    ∀ᶠ s in Scale.large q P, ∀ {wa wb : Nat.Primes → ℝ}, Locked s wa wb d C A →
      Base s d wa → Density d wb → ¬ BandExcess s.b s.m q s.H s.core d wa := by
  let D : ℕ := 2
  let δ : ℝ := 1
  have hδ : 0 < δ := one_pos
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
  intro wa wb hlock ha hb hex
  obtain ⟨cost,hstep,ell,hell,hlog,large⟩ := hlock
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
  apply (large hist3 cov).not_ge
  change cost hist3 ≤ cost [] + δ
  have ha' : 1 / (s.b : ℝ)^39 ≤ δ/3 := hsmall
  have hb' : 8 / (s.m : ℝ) + 9 / s.m ≤ δ/3 := by
    rw [← add_div, show (8:ℝ)+9 = 17 by norm_num]
    exact hlast
  linarith only [hc3,hc2,hc1,cheap,ha',hb']

end FieldTarget.AxisGrowth

#print axioms FieldTarget.AxisGrowth.impossible
#print axioms FieldTarget.AxisGrowth.prevent
#print axioms FieldTarget.AxisGrowth.prevent_regular
