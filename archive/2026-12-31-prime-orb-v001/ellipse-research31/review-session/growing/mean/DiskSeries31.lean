import UnitGrid31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinRootPeeling MellinFilter31 QuartetShiftContinuation Filter
open scoped Topology

def amplitude (j : ℕ) := mode j 0
def rest (r k : ℕ) := MellinRootPeeling.residual r k
def G (r : ℕ) (q : ℂ) : ℂ :=
  (∑ j ∈ Finset.range r, amplitude j / (1-q*node 1 j)) + ∑' k, rest r k * q^k

theorem amplitude_root (j : ℕ) : amplitude j ^ (-2:ℤ) = upper j := by
  rw [amplitude,mode,← Complex.cpow_mul_int]
  have h : quarter 0 = (1:ℂ)/4 := by
    apply Complex.ext <;> norm_num [quarter,Complex.div_re,Complex.div_im]
  rw [h]
  norm_num

theorem grid_amplitude (j k : ℕ) : mode j k = amplitude j * node 1 j ^ k := by
  simpa only [zero_add,mul_one,amplitude] using grid_mode j k 0 1

theorem rest_bound (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ‖rest r k‖ ≤ 2*‖amplitude r‖*‖node 1 r‖^k := by
  have h := ((recover_each_root r).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)).norm
  filter_upwards [h.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))] with k hk
  change ‖rest r k / mode r k‖ < 2 at hk
  rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (mode_nonzero r _)),grid_amplitude,
    norm_mul,norm_pow,← mul_assoc] at hk
  exact hk.le

theorem rest_summable (r : ℕ) {ρ : ℝ} (hp : 0 ≤ ρ) (hs : ρ * ‖node 1 r‖ < 1) :
    Summable (fun k : ℕ => ‖rest r k‖ * ρ^k) := by
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by positivity) hs).mul_left (2 * ‖amplitude r‖))
  filter_upwards [rest_bound r] with k hk
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖rest r k‖ * ρ^k),mul_pow,
    mul_comm (ρ^k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem rest_absolute (r : ℕ) {q : ℂ} (hs : ‖q‖ * ‖node 1 r‖ < 1) :
    Summable (fun k : ℕ => ‖rest r k * q^k‖) := by
  simpa only [norm_mul,norm_pow] using rest_summable r (norm_nonneg q) hs

theorem G_step (r : ℕ) {q : ℂ} (hs : ‖q‖ * ‖node 1 r‖ < 1) :
    G (r+1) q = G r q := by
  have hq : ‖q*node 1 r‖ < 1 := by rwa [norm_mul]
  have hrest : Summable (fun k : ℕ => rest r k * q^k) := (rest_absolute r hs).of_norm
  have hg := (summable_geometric_of_norm_lt_one hq).mul_left (amplitude r)
  have h (k : ℕ) : rest (r+1) k * q^k =
      rest r k * q^k - amplitude r * (q * node 1 r)^k := by
    rw [rest,peel,grid_amplitude,rest,mul_pow]
    ring
  simp only [G,Finset.sum_range_succ,h]
  rw [hrest.tsum_sub hg,tsum_mul_left,tsum_geometric_of_norm_lt_one hq]
  simp only [div_eq_mul_inv]
  ring

theorem G_origin (q : ℂ) : G 0 q = ∑' k : ℕ, data k * q^k := by
  simp [G,rest,MellinRootPeeling.residual,data,sample]

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.amplitude_root
#print axioms SuperZeta.UnitGrid31.grid_amplitude
#print axioms SuperZeta.UnitGrid31.rest_bound
#print axioms SuperZeta.UnitGrid31.rest_summable
#print axioms SuperZeta.UnitGrid31.rest_absolute
#print axioms SuperZeta.UnitGrid31.G_step
#print axioms SuperZeta.UnitGrid31.G_origin
