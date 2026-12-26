import LateSchedule
/- retain adapts OpenAI math Activation/High/Repeat.lean, Grow.covers,
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0, see UPSTREAM-LICENSE.txt.
   Keep the inclusion from assemble to allow subsequent periods. -/
noncomputable section
namespace Orbit23
open Real Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open private assemble from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Repeat

private lemma retain {cost : Hist → ℝ} {base : Hist} {stage : Stage} {step : ℝ}
     (grow : Grow cost base stage step) (r : Radius)
    {ell : ℝ} (hell : 1 < ell) {n : ℕ} (hn : 0 < n) (hmesh : log ell / n ≤ r.inner) :
    ∃ hist, base.flatten ⊆ hist.flatten ∧ Covers r hist ell ∧ cost hist ≤ cost base + n * step := by
  let mesh := log ell / n
  have hell' : 0 < log ell := log_pos hell
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < mesh := div_pos hell' hn'
  obtain ⟨hist, _, hp, _, hc, keep, ht⟩ :=
    assemble grow r 0 hell' (fun i => i * mesh) n
  refine ⟨hist, keep, ?_, hc⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs' : 0 < s := one_pos.trans_le hs
  let k : ℕ := ⌊log s / mesh⌋₊
  have hk₁ : (k : ℝ) * mesh ≤ log s :=
    (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg (log_nonneg hs) hm.le))
  have hk₂ : log s < (k + 1 : ℝ) * mesh :=
    (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  -- Reduce the grid index modulo n.
  let i := k % n
  let j := k / n
  have hdiv : (i : ℝ) + n * (j : ℝ) = k := by exact_mod_cast Nat.mod_add_div k n
  obtain ⟨a, ha⟩ := ht i (Nat.mod_lt k hn)
  have hpow : 0 < ell ^ (j + a) := pow_pos (one_pos.trans hell) _
  refine ⟨j + a, _, hp.used _ ha, Batch.mem_core.mpr ⟨div_pos hs' hpow, ?_⟩⟩
  simp only [log_div hs'.ne' hpow.ne', log_pow, Nat.cast_add]
  have hsub :
      log s - (j + a : ℝ) * log ell - (i * mesh - a * log ell) = log s - k * mesh := by
    rw [← hdiv, show log ell = mesh * n from (div_mul_cancel₀ _ hn'.ne').symm]
    ring
  rw [hsub, abs_of_nonneg (sub_nonneg.mpr hk₁)]
  exact le_trans (by linarith : log s - k * mesh ≤ mesh) hmesh

private lemma keep_grid {r : Radius} {base : Hist} {cost : Hist → ℝ} {stage : Stage}
    {m M : ℝ} (hm : 0 < m)
    (grow : Grow cost base stage (9 * exp (-(r.inner*M/6 + 16*log m)/2)))
    {ell : ℝ} (he : 1 < ell) :
    ∃ hist, base.flatten ⊆ hist.flatten ∧ Covers r hist ell ∧ 2*cost hist ≤ 2*cost base +
      18 * (⌈log ell / r.inner⌉₊ : ℝ) / m^8 * exp (-(r.inner*M)/12) := by
  have hr := r.inner_pos
  have pos := div_pos (log_pos he) hr
  have hn := Nat.ceil_pos.mpr pos
  have mesh : log ell / (⌈log ell / r.inner⌉₊ : ℝ) ≤ r.inner := by
    rw [div_le_iff₀ (by exact_mod_cast hn : 0 < (⌈log ell / r.inner⌉₊ : ℝ)),mul_comm]
    exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  obtain ⟨t,keep,cov,bill⟩ := retain grow r he hn mesh
  refine ⟨t,keep,cov,(mul_le_mul_of_nonneg_left bill (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_⟩
  rw [show -(r.inner*M/6 + 16*log m)/2 = -(r.inner*M)/12 + -((↑(8:ℕ):ℝ)*log m)
        by push_cast; ring, exp_add,exp_neg ((↑(8:ℕ):ℝ)*log m),exp_natCast_mul,exp_log hm]
  ring


theorem many {q : ℕ} {P : ScaleParams} (s : Scale q P)
    {base : Hist} {cost : Hist → ℝ} {stage : Stage}
    (grow : Grow cost base stage (9 * exp (-((radius P).inner * stock s / 6 + 16*log s.m)/2)))
    (E : Finset ℕ) (valid : ∀ e ∈ E, 1 < e) :
    ∃ t, base.flatten ⊆ t.flatten ∧ (∀ e ∈ E, Covers (radius P) t e) ∧
      2*cost t ≤ 2*cost base + ∑ e ∈ E, late s e := by
  induction E using Finset.induction_on with
  | empty => exact ⟨base,List.Subset.refl _,by simp,by simp⟩
  | @insert e E he ih =>
    obtain ⟨t,sub,cov,bill⟩ := ih (fun a ha => valid a (Finset.mem_insert_of_mem ha))
    have step : Grow cost t stage (9 * exp (-((radius P).inner * stock s / 6 + 16*log s.m)/2)) :=
      fun h hh => grow h (fun _ a => hh (sub a))
    have hel : (1:ℝ) < e := by exact_mod_cast valid e (Finset.mem_insert_self ..)
    obtain ⟨u,keep,new,price⟩ := keep_grid (by exact_mod_cast s.m_pos : (0:ℝ) < s.m) step hel
    refine ⟨u,fun _ a => keep (sub a),?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|mem
      · exact new
      filter_upwards [cov a mem] with x hx
      obtain ⟨j,b,hb,found⟩ := hx
      exact ⟨j,b,keep hb,found⟩
    · rw [Finset.sum_insert he]
      change 2*cost u ≤ 2*cost t + late s e at price
      linarith only [bill,price]

#print axioms many
end Orbit23
