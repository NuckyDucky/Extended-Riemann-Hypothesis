import OddLevels

/-!
# Truncating the moments of the nonreal pairs

I compare each pair with the drop in a reciprocal power across
one integer step. The finite sum telescopes before I pass to the limit.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds Finset
open scoped ComplexConjugate
noncomputable section

private theorem reciprocal_step {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    2 / (x+1)^(r+1) ≤ 2 / (r*x^r) - 2 / (r*(x+1)^r) := by
  have hb : 1 + (r:ℝ) * (1/(x+1)) ≤ ((x+1)/x)^r := by
    apply (one_add_mul_le_pow (by linarith [show 0 < 1/(x+1) by positivity] :
      (-2:ℝ) ≤ 1/(x+1)) r).trans
    apply pow_le_pow_left₀ (by positivity)
    rw [add_div, div_self hx.ne']
    exact add_le_add le_rfl (one_div_le_one_div_of_le hx (by linarith))
  rw [div_pow] at hb
  rw [pow_succ]
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  field_simp at hb ⊢
  linarith

private theorem pair_bound {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    ‖((node n)⁻¹)^m + ((conj (node n))⁻¹)^m‖ ≤
      2 / ((2*(m:ℝ)-1)*(n:ℝ)^(2*m-1)) -
      2 / ((2*(m:ℝ)-1)*((n:ℝ)+1)^(2*m-1)) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := level_coordinates n
  have hu : (n:ℝ)+1 ≤ ‖u (levelHeight n)‖ :=
    (h.1.trans h.2.1).trans (Complex.re_le_norm (u (levelHeight n)))
  refine (norm_add_le _ _).trans ?_
  simp only [norm_pow,norm_inv,Complex.norm_conj,node,inv_pow,← pow_mul]
  rw [← two_mul, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by positivity) hu (2*m))).trans ?_
  have he := reciprocal_step (r:=2*m-1) (by omega) hx
  rw [show 2*m-1+1=2*m by omega,Nat.cast_sub (by omega : 1 ≤ 2*m)] at he
  push_cast at he
  exact he

theorem moment_tail {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ‖∑' j : ℕ, (((node (j+N))⁻¹)^m + ((conj (node (j+N)))⁻¹)^m)‖ ≤
      2 / ((2*(m:ℝ)-1)*(N:ℝ)^(2*m-1)) := by
  let f := fun j : ℕ => ((node (j+N))⁻¹)^m + ((conj (node (j+N)))⁻¹)^m
  let B := fun j : ℕ => 2 / ((2*(m:ℝ)-1)*((j+N:ℕ):ℝ)^(2*m-1))
  have hp : 0 < 2*(m:ℝ)-1 := by
    have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hsum (k : ℕ) : ∑ j ∈ range k, ‖f j‖ ≤ B 0 := by
    calc
      _ ≤ ∑ j ∈ range k, (B j - B (j+1)) := by
        apply sum_le_sum
        intro j _
        simpa only [B,f,Nat.add_right_comm j 1 N,Nat.cast_succ] using
          (pair_bound hm (n:=j+N) (by omega))
      _ = B 0 - B k := sum_range_sub' B k
      _ ≤ B 0 := sub_le_self _ (by unfold B; positivity)
  have hs := summable_of_sum_range_le (fun j => norm_nonneg (f j)) hsum
  simpa only [f,B,zero_add] using
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_range_le hsum)

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.moment_tail
