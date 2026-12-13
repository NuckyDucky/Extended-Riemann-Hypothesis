import OddConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Exact boundary of summability

An unordered sum on the boundary would dominate real exponents just
above 1/2. Its finite limit there would force the nonzero residue to vanish.
-/
namespace SuperZeta.OddScale
open UnitSpectrum Filter Topology Set
noncomputable section
local notation "Index" => Unit ⊕ (ℕ ⊕ ℕ)

private theorem remove_phase {z : ℂ}
    (hz : Summable (fun j => squaredRoot j ^ (-z))) :
    Summable fun j => ‖squaredRoot j‖ ^ (-z.re) := by
  refine .of_nonneg_of_le (fun i => by positivity) ?_
    (hz.norm.mul_right (Real.exp (Real.pi * |z.im|)))
  intro j
  have he : Real.exp ((squaredRoot j).arg * (-z).im) ≤ Real.exp (Real.pi * |z.im|) := by
    apply Real.exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [abs_mul,Complex.neg_im,abs_neg]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  rw [Complex.norm_cpow_of_ne_zero (root_ne_zero j), Complex.neg_re]
  exact le_trans (le_of_eq (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm)
    (mul_le_mul_of_nonneg_left he (by positivity))

private theorem approach :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1/2)) (𝓝[≠] (1/2:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := (1/2:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (1/2:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change (t:ℂ) ≠ 1/2
    intro he
    have hreal := congrArg Complex.re he
    norm_num at hreal
    exact (show (1/2:ℝ) < t from ht).ne' hreal

theorem root_residue_real :
    Tendsto (fun t : ℝ => ((t:ℂ)-1/2)*rootSum t) (𝓝[>] (1/2)) (𝓝 (Real.pi : ℂ)⁻¹) := by
  have hu := full_half
  unfold HasHalfResidue at hu
  apply (hu.comp approach).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : rootSum t = continuation t := (root_hasSum_halfPlane
    (s:=(t:ℂ)) (show 1/2 < t from ht)).tsum_eq
  exact congrArg (fun w => ((t:ℂ)-1/2) * w) he.symm

theorem root_summable_iff (z : ℂ) :
    Summable (fun j => squaredRoot j ^ (-z)) ↔ 1/2 < z.re := by
  refine ⟨fun hz => ?_,root_summable⟩
  by_contra! h
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (1/2)) (𝓝 (1/2:ℂ)) :=
    approach.mono_right nhdsWithin_le_nhds
  have hf : Tendsto (fun t : ℝ => rootSum t) (𝓝[>] (1/2)) (𝓝 (rootSum (1/2))) := by
    apply tendsto_tsum_of_dominated_convergence
      (f:=fun (t : ℝ) (i : Index) => squaredRoot i ^ (-(t:ℂ)))
      ((remove_phase hz).add (root_majorant (σ:=1) (by norm_num)))
    · intro j
      exact (continuousAt_const_cpow (a:=squaredRoot j) (root_ne_zero j)).tendsto.comp ht.neg
    · filter_upwards [self_mem_nhdsWithin,
        eventually_lt_nhds (show (1/2:ℝ) < 1 by norm_num) |>.filter_mono
          (nhdsWithin_le_nhds (s:=Ioi (1/2:ℝ)))] with t hl hr
      intro i
      rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
      rcases le_total ‖squaredRoot i‖ 1 with hi | hi
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (root_ne_zero i)) hi
            (neg_le_neg hr.le))
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_le hi (neg_le_neg
            (h.trans (show 1/2 < t from hl).le))) (by positivity)
  have he := tendsto_nhds_unique root_residue_real ((ht.sub_const (1/2:ℂ)).mul hf)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [hpi] at he

theorem no_sum_half :
    ¬ Summable (fun j => squaredRoot j ^ (-(1/2:ℂ))) := by
  rw [root_summable_iff]
  norm_num

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.root_residue_real
#print axioms SuperZeta.OddScale.root_summable_iff
#print axioms SuperZeta.OddScale.no_sum_half
