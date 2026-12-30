import LateGrid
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

/-- A common first and middle history works before the period is chosen.
    'cost' uses 2n lanes, so all displayed increments charge both copies. -/
theorem ready_pool (C : ℝ) :
    ∀ᶠ s in Scale.large q P, ∀ wa wb, Density 6 wa → Density 3 wb →
      BandExcess s.b s.m q s.H s.core 6 wa →
      ∀ {cost : Hist → ℝ}, Step s wa wb (height s 6 C) cost →
      ∃ base, 2*cost base ≤ 2*cost [] + startup s ∧
        Grow cost base .third (9 * exp (-((radius P).inner * stock s / 6 + 16*log s.m)/2)) := by
  have hr := (radius P).inner_pos
  have hd := delta_pos P
  have tl : Tendsto (fun s : Scale q P => log s.m) (Scale.large q P) atTop :=
    tendsto_log_atTop.comp Scale.tendsto_m_real
  filter_upwards [eventually_first C,eventually_log (P.c⁻¹),
    tl.eventually (eventually_height_error C hd),
    tl.eventually (eventually_height_error C one_pos),
    (tl.const_mul_atTop hd).eventually (eventually_ge_atTop 1),
    tl.eventually (eventually_middle_cost (show 0 < 102/(radius P).inner by positivity)
      (show 0 < 2*delta P by positivity))] with s h1 hc he he' hu hM
  intro wa wb ha hb hex cost hstep
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hl : 0 ≤ log s.m := by linarith [h1.1]
  have hcard := s.regH.card_le.trans (hc.trans (by exact_mod_cast s.b_le_m : (s.b:ℝ) ≤ s.m))
  obtain ⟨cap,hist1,pool1,hcap,hp1,hn1,hc1⟩ :=
    first_pool s hstep hex h1.1 h1.2.1 hcard
  have h2 : C * √(log s.m) + 4*(delta P * log s.m) + 2 ≤
      (radius P).inner * pool1.card / 3 := by
    have big := mul_le_mul_of_nonneg_left hn1 hr.le
    unfold delta at he ⊢
    linarith only [big, he, mul_nonneg (mul_pos hr P.c_pos).le hl]
  have expand2 := Orbit23.propagate s hp1 hcap (by decide) ha hb hstep Stage.first_canBack
    (show 2 ≤ 4*(delta P * log s.m) by linarith) (by norm_num; exact h2)
  obtain ⟨hist2,pool2,hp2,hn2,hc2⟩ := expand2.pool (radius P) cap ⌈stock s⌉₊
  refine ⟨hist2,?_,?_⟩
  · unfold startup
    have disc := middle_bill (show 0 ≤ delta P * log s.m by linarith)
    unfold stock at *
    simp only [div_eq_mul_inv] at hc1 hc2 disc ⊢
    linarith only [hc1,hc2,disc]
  have big : 102 * log s.m ≤ (radius P).inner * stock s := by
    rw [show -(2*delta P*log s.m)/2 = -(delta P*log s.m) by ring,exp_neg,
      ← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (exp_pos _),one_mul] at hM
    have hceil := Nat.le_ceil (102 / (radius P).inner * log s.m)
    have h : 102 / (radius P).inner * log s.m ≤ stock s := by
      unfold stock
      linarith only [hceil,hM,Nat.cast_nonneg (α := ℝ) ⌈102/(radius P).inner*log s.m⌉₊]
    rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_comm (stock s)] at h
    exact h
  have expand3 := Orbit23.propagate s hp2 hcap (by decide) ha hb hstep Stage.second_canBack
    (show 2 ≤ (radius P).inner*stock s/6 + 16*log s.m by linarith [h1.1]) (by
      rw [hn2]
      norm_num
      linarith only [big, he', mul_le_mul_of_nonneg_left (Nat.le_ceil (stock s)) hr.le])
  exact expand3

theorem late_schedule (C : ℝ) :
    ∀ᶠ s in Scale.large q P, ∀ wa wb, Density 6 wa → Density 3 wb →
      BandExcess s.b s.m q s.H s.core 6 wa →
      ∀ {cost : Hist → ℝ}, Step s wa wb (height s 6 C) cost →
      ∃ base, 2*cost base ≤ 2*cost [] + startup s ∧
        ∀ ell : ℝ, 1 < ell → ∃ t, Covers (radius P) t ell ∧
          2*cost t ≤ 2*cost base + late s ell := by
  filter_upwards [ready_pool (P := P) (q := q) C] with s hs
  intro wa wb ha hb ex cost st
  obtain ⟨base,hb0,grow⟩ := hs wa wb ha hb ex st
  exact ⟨base,hb0,fun _ hell => grid (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ)) grow hell⟩

#print axioms late_schedule
end Orbit23
