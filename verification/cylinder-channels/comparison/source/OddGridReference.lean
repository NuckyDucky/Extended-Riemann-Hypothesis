import OddGridOrigin

/-!
# The integer reference and the removable value at the half-pole

I use the divided difference of 2^w at w=1 with Mathlib's entire
completion of (w-1) ζ(w).
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum OddScale Complex Filter Topology
noncomputable section
local notation "P" => (Real.pi : ℂ)

private theorem grid_mode (s : ℂ) (n : ℕ) :
    grid n ^ (-s) = P ^ (-(2*s)) * (1 / ((n+1 : ℕ):ℂ)^(2*s)) := by
  have hp : 0 < endpoint n ^ 2 := by unfold endpoint; positivity
  have hlog : Real.log (endpoint n ^ 2) =
      2 * (Real.log Real.pi + Real.log ((n+1:ℕ):ℝ)) := by
    rw [Real.log_pow,endpoint,Real.log_mul Real.pi_ne_zero (by positivity)]
    push_cast
    rfl
  rw [grid,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n)),
    ← Complex.ofReal_log hp.le, ← Complex.ofReal_log Real.pi_pos.le,← Complex.natCast_log,hlog,
    one_div,← Complex.exp_neg,← Complex.exp_add]
  push_cast
  ring_nf

theorem grid_reference {s : ℂ} (hs : 1/2 < s.re) :
    HasSum (fun n : ℕ => 2 * grid n^(-s)) (2*P^(-(2*s))*riemannZeta (2*s)) := by
  have hw : 1 < (2*s).re := by simp [two_mul]; linarith
  have hne : 2*s ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
  have h : HasSum (fun n : ℕ => 1 / (n:ℂ)^(2*s)) (riemannZeta (2*s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    exact (Complex.summable_one_div_nat_cpow.mpr hw).hasSum
  have ht : HasSum (fun n : ℕ => 1 / ((n+1:ℕ):ℂ)^(2*s)) (riemannZeta (2*s)) := by
    let f := fun n : ℕ => 1 / (n:ℂ)^(2*s)
    change HasSum (fun n => f (n+1)) (riemannZeta (2*s))
    rw [hasSum_nat_add_iff]
    simpa [f,Complex.zero_cpow hne] using h
  exact (ht.mul_left (2*P^(-(2*s)))).congr_fun (fun n => by rw [grid_mode]; ring)

def integerContinuation (s : ℂ) : ℂ :=
  Reference.entireCorrection 1 s +
    2 * P ^ (-(2*s)) * dslope (fun w : ℂ => (2:ℂ)^w) 1 (2*s) * riemannZeta₁ (2*s)

theorem continuation_diff : Differentiable ℂ integerContinuation := by
  have hd : Differentiable ℂ (fun w : ℂ => (2:ℂ)^w) :=
    differentiable_id.const_cpow (.inl (by norm_num))
  have hq : Differentiable ℂ (dslope (fun w : ℂ => (2:ℂ)^w) 1) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn
  have hm : Differentiable ℂ (fun s : ℂ => 2*s) := differentiable_id.const_mul _
  exact (Reference.entireCorrection_differentiable (by norm_num : (0:ℝ) ≤ 1)).add
    ((((hm.neg.const_cpow (.inl (by exact_mod_cast Real.pi_ne_zero : P ≠ 0))).const_mul 2).mul
      (hq.comp hm)).mul (differentiable_riemannZeta₁.comp hm))

theorem integer_off_pole {s : ℂ} (h : 2*s ≠ 1) :
    integerContinuation s = gridDifference s := by
  rw [integerContinuation,dslope_of_ne _ h,slope_def_field,gridDifference,continuation,
    Spectrum.riemannFactor,Complex.cpow_one,riemannZeta_eq_inv_sub_mul h]
  ring

theorem integer_at_pole : integerContinuation (1/2) =
    Reference.entireCorrection 1 (1/2) + 4*Complex.log 2/P := by
  have h : deriv (fun w : ℂ => (2:ℂ)^w) 1 = 2*Complex.log 2 := by
    simpa using ((hasDerivAt_id' (1:ℂ)).const_cpow (c:=(2:ℂ)) (.inl (by norm_num))).deriv
  rw [integerContinuation,show 2*(1/2:ℂ) = 1 by norm_num,dslope_same,h,riemannZeta₁_one,
    Complex.cpow_neg,Complex.cpow_one]
  ring

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.grid_reference
#print axioms SuperZeta.RelativeSeries.continuation_diff
#print axioms SuperZeta.RelativeSeries.integer_off_pole
#print axioms SuperZeta.RelativeSeries.integer_at_pole
