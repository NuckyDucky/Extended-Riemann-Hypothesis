import Mathlib.Analysis.Complex.RealDeriv
import Grid31
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace OrbContinuous.Sign
open Filter MeasureTheory ProbabilityTheory Set Asymptotics PrimeOrb.Landau Real
open scoped Topology
set_option maxHeartbeats 1200000
variable {s α b : ℝ} {f : ℝ → ℝ}

/-- A real integrable density vanishing beyond T has entire Laplace transform. -/
theorem compact_transform (V : ℝ → ℝ) (hv : Integrable V)
    (T : ℝ) (ht : ∀ x, T < x → V x = 0) : AnalyticOnNhd ℂ (laplace V) univ := by
  have hl : LocallyIntegrableOn V (Ici 0) := hv.locallyIntegrable.locallyIntegrableOn _
  have h (d : ℝ) : V =O[atTop] (fun x => exp (d*x)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_gt_atTop T] with x hx
    simp [ht x hx]
  have hn (z : ℂ) : z.re ∈ interior (integrableExpSet delay (part (-V))) :=
    (negative_part hl (h (z.re-1))).inside (by linarith)
  have hp (z : ℂ) : z.re ∈ interior (integrableExpSet delay (part V)) := by
    simpa only [neg_neg] using (negative_part hl.neg (h (z.re-1)).neg_left).inside
      (show z.re-1 < z.re by linarith)
  have e : laplace V = complexMGF delay (part V) - complexMGF delay (part (-V)) :=
    funext fun z => split_transform hl.aestronglyMeasurable.aemeasurable (hp z) (hn z)
  rw [e]
  exact fun z _ => (analyticAt_complexMGF (hp z)).sub (analyticAt_complexMGF (hn z))

theorem err_entire (hs : 0 < s) (hf : Continuous f) (n : ℕ) :
    Differentiable ℂ (fun z => err s f z n) := by
  let V := (cells s n).indicator f
  have hi : Integrable V :=
    (hf.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have ht : ∀ x, time s (n+1) < x → V x = 0 := fun x hx =>
    indicator_of_notMem (fun h : x ∈ cells s n => hx.not_ge h.2.le) _
  have e (z : ℂ) : laplace V z = ∫ x in cells s n, kernel f z x := by
    have eq : (fun x : ℝ => (V x:ℂ)*Complex.exp (-(z*x))) =
        (cells s n).indicator (kernel f z) := by
      ext x
      by_cases h : x ∈ cells s n <;> simp [h,V,kernel]
    have sub : cells s n ⊆ Ici 0 := fun x hx => (time_nonneg hs n).trans hx.1
    unfold laplace
    rw [eq,integral_indicator (show MeasurableSet (cells s n) from measurableSet_Ico),
      Measure.restrict_restrict_of_subset sub]
  intro z
  simp only [err,← e]
  exact DifferentiableAt.sub (by fun_prop) ((compact_transform V hi _ ht z trivial).differentiableAt)

def correction (s : ℝ) (f : ℝ → ℝ) (z : ℂ) := ∑' n, err s f z n

def CellControl (s α : ℝ) (f : ℝ → ℝ) :=
  ∀ z : ℂ, α-1/s < z.re → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∃ a D : ℝ, α-1/s < a ∧ 0 ≤ D ∧ ∀ w ∈ U, a ≤ w.re ∧
      ∀ n, ∀ x ∈ cells s n, ‖kernel f w (time s n) - kernel f w x‖ ≤
        D * exp ((α-w.re)*time s n) * (x-time s n)

theorem correction_analytic (hs : 0 < s) (hf : Continuous f) (hc : CellControl s α f) :
    AnalyticOnNhd ℂ (correction s f) {z | α-1/s < z.re} := by
  intro z hz
  obtain ⟨U,hu,hz',a,D,ha,hd,H⟩ := hc z hz
  let p := 2 - (α-a)*s
  have hp : 1 < p := by
    have h : α-a < 1/s := by linarith
    unfold p
    linarith [(lt_div_iff₀ hs).mp h]
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  suffices DifferentiableOn ℂ (correction s f) U from this.analyticOnNhd hu z hz'
  refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n w => err s f w n)
    (h.mul_left (D*s^2)) (fun n => (err_entire hs hf n).differentiableOn) hu ?_
  intro n w hw
  obtain ⟨hw',hl⟩ := H w hw
  have hi : IntegrableOn (kernel f w) (cells s n) :=
    (Continuous.integrableOn_Icc (by unfold kernel; fun_prop)).mono_set Ico_subset_Icc_self
  refine (err_bound hs f w n (by positivity) hi (hl n)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hw') (time_nonneg hs n))) hd)
      (pow_le_pow_left₀ (inc_bounds hs n).1 (inc_bounds hs n).2 2)
      (by positivity) (by positivity)).trans ?_
  have h1 : 0 < (n:ℝ)+1 := by positivity
  simp only [p,time,Real.rpow_def_of_pos h1]
  rw [show log ((n:ℝ)+1)*(2-(α-a)*s) =
    (2:ℕ)*log ((n:ℝ)+1) - (α-a)*(s*log ((n:ℝ)+1)) by push_cast; ring,
    Real.exp_sub,Real.exp_natCast_mul,Real.exp_log h1,inv_div,div_pow]
  exact le_of_eq (by ring)

#print axioms compact_transform
#print axioms err_entire
#print axioms correction_analytic

end OrbContinuous.Sign
end
