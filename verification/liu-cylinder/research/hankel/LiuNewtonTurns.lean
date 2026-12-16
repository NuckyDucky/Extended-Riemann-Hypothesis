import LiuNewtonDisk
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Multiply all rotations of a function to project its logarithmic derivative
onto the orders n with k ∣ n+1. Only a neighbourhood of zero is used. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Metric Filter Topology Finset
open scoped ComplexOrder

structure SeriesData (R : ℝ) (G L : ℂ → ℂ) (c : ℕ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball 0 R)
  at_zero : G 0 = 1
  ode : deriv G =ᶠ[𝓝 0] G * L
  series : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => c n * z^n) (L z)

variable {G H L W : ℂ → ℂ} {R : ℝ} {c d : ℕ → ℂ}

theorem SeriesData.mul (h : SeriesData R G L c) (h' : SeriesData R H W d)
    (hR : 0 < R) : SeriesData R (G * H) (L + W) (c + d) := by
  refine ⟨h.diff.mul h'.diff,by simp [h.at_zero,h'.at_zero],?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) hR,h.ode,h'.ode] with z hz hg hh
    rw [deriv_mul (h.diff.differentiableAt (isOpen_ball.mem_nhds hz))
      (h'.diff.differentiableAt (isOpen_ball.mem_nhds hz)),hg,hh]
    simp only [Pi.mul_apply,Pi.add_apply]
    ring
  · filter_upwards [h.series,h'.series] with z hz hz'
    simpa only [Pi.add_apply,add_mul] using hz.add hz'

theorem SeriesData.turn (h : SeriesData R G L c) (hR : 0 < R) {u : ℂ} (hu : ‖u‖ = 1) :
    SeriesData R (fun z => G (u*z)) (fun z => u * L (u*z))
      (fun n => u^(n+1) * c n) := by
  have hb {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : u*z ∈ ball (0:ℂ) R := by
    simpa [mem_ball,norm_mul,hu] using hz
  have hd (z : ℂ) : HasDerivAt (fun w => u*w) u z := by
    simpa using (hasDerivAt_id' z).const_mul u
  have ht : Tendsto (fun z => u*z) (𝓝 0) (𝓝 0) := by
    simpa using (hd 0).continuousAt.tendsto
  refine ⟨fun z hz => ((h.diff.differentiableAt
    (isOpen_ball.mem_nhds (hb hz))).comp z (hd z).differentiableAt).differentiableWithinAt,
    by simp [h.at_zero],?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:ℂ) hR,ht.eventually h.ode] with z hz he
    have hh := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hb hz))).hasDerivAt.comp z (hd z)
    change deriv (G ∘ fun w => u*w) z = G (u*z) * (u * L (u*z))
    rw [hh.deriv,he,Pi.mul_apply]
    ring
  · filter_upwards [ht.eventually h.series] with z hz
    refine (hz.mul_left u).congr_fun fun n => ?_
    rw [mul_pow,pow_succ]
    ring

theorem SeriesData.orbit (h : SeriesData R G L c) (hR : 0 < R)
    {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    SeriesData R (fun z => ∏ i ∈ range k, G (u^i*z))
      (fun z => ∑ i ∈ range k, u^i * L (u^i*z))
      (fun n => ∑ i ∈ range k, (u^i)^(n+1) * c n) := by
  induction k with
  | zero =>
    simp only [range_zero,prod_empty,sum_empty]
    exact ⟨differentiableOn_const _, rfl, by filter_upwards with z; simp, Eventually.of_forall fun z => by simp⟩
  | succ k ih =>
    simp only [sum_range_succ,prod_range_succ]
    exact ih.mul (h.turn hR (u:=u^k) (by rw [norm_pow,hu,one_pow])) hR

theorem orbit_sum {u : ℂ} {k : ℕ} (hu : IsPrimitiveRoot u k) (n : ℕ) (a : ℂ) :
    (∑ i ∈ range k, (u^i)^(n+1)*a) = if k ∣ n+1 then (k:ℂ)*a else 0 := by
  simp_rw [← pow_mul, mul_comm _ (n+1),pow_mul]
  rw [← sum_mul]
  split_ifs with h
  · simp [(hu.pow_eq_one_iff_dvd _).mpr h]
  · have hn := mt (hu.pow_eq_one_iff_dvd _).mp h
    rw [geom_sum_eq hn,← pow_mul,mul_comm (n+1) k,pow_mul,hu.pow_eq_one,one_pow,sub_self,zero_div,zero_mul]

def Progression (q : ℕ → ℝ) (R : ℝ) (k : ℕ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, k ∣ n+1 → 0 ≤ q n + (M:ℝ)/R^(n+1)

theorem disk_of_progression {F : ℂ → ℂ} {a : ℝ} {q : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hF : Differentiable ℂ F) (ha : F a ≠ 0) (hR : 0 < R)
    (hex : Expansion F a q) (hb : Progression q R k)
    {s : ℂ} (hs : dist s (a:ℂ) < R) : F s ≠ 0 := by
  obtain ⟨M,hM⟩ := hb
  let G := corrected F a R M
  let L := adjusted F a R M
  let v := fun n : ℕ => ((q n + (M:ℝ)/R^(n+1):ℝ):ℂ)
  obtain ⟨hg,h₀,he⟩ := corrected_diff hF ha hR M
  have h : SeriesData R G L v := ⟨hg,h₀,he,adjusted_series hR hex M⟩
  have hu := Complex.isPrimitiveRoot_exp k hk.ne'
  have hf := h.orbit hR (hu.norm'_eq_one hk.ne') k
  obtain ⟨hl,hc⟩ := from_series hf.series
  have hn := nonzero hR hf.diff hl hf.at_zero hf.ode (by
    intro n
    rw [hc,orbit_sum hu]
    split_ifs with hd
    · exact mul_nonneg (by positivity) (by unfold v; exact_mod_cast hM n hd)
    · exact le_rfl) (z:=(a:ℂ)-s)
      (by rwa [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm])
  intro hx
  apply hn
  apply prod_eq_zero (mem_range.mpr hk)
  simp [G,corrected,hx]

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.disk_of_progression
