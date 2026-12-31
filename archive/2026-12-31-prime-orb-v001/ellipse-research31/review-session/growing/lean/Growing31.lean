import UnitGrid31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinRootPeeling MellinFilter31 Filter
open scoped Topology

def act (P : Polynomial ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * f (k+i)

def term (P : Polynomial ℂ) (ρ : ℝ) (k : ℕ) : ℝ :=
  (ρ^k * ‖act P data k‖)^2

theorem act_mode (P : Polynomial ℂ) (j k : ℕ) :
    act P (fun l => mode j l) k = mode j k * P.eval (node 1 j) := by
  rw [act,Polynomial.eval_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := grid_mode j i (k:ℝ) 1
  rw [mul_one] at h
  rw [Nat.cast_add,h]
  ring

theorem act_residual (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) (k : ℕ) :
    act P data k = act P (fun l => residual r l) k := by
  induction r with
  | zero => simp [act,MellinRootPeeling.residual,data,sample]
  | succ r ih =>
    rw [ih (fun i hi => hz i (by omega))]
    have h := act_mode P r k
    rw [hz r (by omega),mul_zero] at h
    unfold act at *
    simp only [peel,mul_sub,Finset.sum_sub_distrib,h,sub_zero]

theorem act_limit (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) :
    Tendsto (fun k : ℕ => act P data k / mode r k) atTop (𝓝 (P.eval (node 1 r))) := by
  simp_rw [act_residual P r hz,act,Finset.sum_div,mul_div_assoc]
  rw [Polynomial.eval_eq_sum_range]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := (filter_limit r 1 [] i).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)
  simp only [Function.comp_def,E31.Tao.run,E31.Tao.eval,List.map_nil,List.prod_nil,mul_one] at h
  simp only [Nat.cast_add]
  exact h.const_mul _

def scaleSq (P : Polynomial ℂ) (r k : ℕ) : ℝ :=
  ‖act P data k / mode r k‖^2 * ‖mode r 0‖^2

theorem scale_limit (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) :
    Tendsto (scaleSq P r) atTop (𝓝 (‖P.eval (node 1 r)‖^2 * ‖mode r 0‖^2)) :=
  ((act_limit P r hz).norm.pow 2).mul_const _

theorem term_factor (P : Polynomial ℂ) (ρ : ℝ) (r k : ℕ) :
    term P ρ k = scaleSq P r k * ((ρ * ‖node 1 r‖)^2)^k := by
  have hg := grid_mode r k 0 1
  rw [zero_add,mul_one] at hg
  have hn : ‖mode r (k:ℝ)‖ ≠ 0 := norm_ne_zero_iff.mpr (mode_nonzero r _)
  have h : ‖mode r (k:ℝ)‖ = ‖mode r 0‖ * ‖node 1 r‖^k := by
    rw [hg,norm_mul,norm_pow]
  rw [term,scaleSq,norm_div,← pow_mul, Nat.mul_comm 2 k,pow_mul,mul_pow (ρ:ℝ)]
  field_simp
  rw [h]
  ring

theorem detected_zero (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0)
    (hw : 1 ≤ ρ * ‖node 1 r‖) (hs : Summable (term P ρ)) :
    P.eval (node 1 r) = 0 := by
  have h : ‖P.eval (node 1 r)‖^2 * ‖mode r 0‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto' (scale_limit P r hz) hs.tendsto_atTop_zero
    intro k
    rw [term_factor P ρ r k]
    exact le_mul_of_one_le_right (by unfold scaleSq; positivity)
      (one_le_pow₀ (one_le_pow₀ hw))
  by_contra he
  exact (not_lt_of_ge h) (mul_pos (pow_pos (norm_pos_iff.mpr he) _)
    (pow_pos (norm_pos_iff.mpr (mode_nonzero r 0)) _))

theorem weighted_energy_iff (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ) (hp : 0 ≤ ρ)
    (hfast : ∀ j < r, 1 ≤ ρ * ‖node 1 j‖) (hslow : ρ * ‖node 1 r‖ < 1) :
    Summable (term P ρ) ↔ ∀ j < r, P.eval (node 1 j) = 0 := by
  constructor
  · intro hs j hj
    induction j using Nat.strong_induction_on with
    | ind j ih => exact detected_zero P ρ j (fun i hi => ih i hi (hi.trans hj)) (hfast j hj) hs
  · intro hz
    have hq : (ρ * ‖node 1 r‖)^2 < 1 :=
      pow_lt_one₀ (by positivity) hslow (by decide)
    let C := ‖P.eval (node 1 r)‖^2 * ‖mode r 0‖^2 + 1
    have hs := (summable_geometric_of_lt_one (sq_nonneg _) hq).mul_left C
    apply Summable.of_norm_bounded_eventually_nat hs
    filter_upwards [(scale_limit P r hz).eventually (gt_mem_nhds
      (show ‖P.eval (node 1 r)‖^2 * ‖mode r 0‖^2 < C by unfold C; linarith))] with k hk
    rw [Real.norm_of_nonneg (show 0 ≤ term P ρ k from sq_nonneg _),term_factor P ρ r k]
    exact mul_le_mul_of_nonneg_right (le_of_lt hk) (by positivity)

theorem node_decreasing : StrictAnti (fun j : ℕ => ‖node 1 j‖) := by
  intro i j hij
  change ‖node 1 j‖ < ‖node 1 i‖
  rw [node_norm,node_norm,Real.exp_lt_exp,mul_one,mul_one]
  exact mul_lt_mul_of_pos_left (angle_order hij) (by norm_num)

theorem weighted_interval (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ)
    (_hr : 0 < r)
    (hl : 1 / ‖node 1 (r-1)‖ ≤ ρ) (hu : ρ < 1 / ‖node 1 r‖) :
    Summable (fun k : ℕ => ‖(ρ:ℂ)^k * act P data k‖^2) ↔
      ∀ j < r, P.eval (node 1 j) = 0 := by
  have hn (j : ℕ) : 0 < ‖node 1 j‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hp : 0 ≤ ρ := (one_div_pos.mpr (hn _)).le.trans hl
  have hf (j : ℕ) (hj : j < r) : 1 ≤ ρ * ‖node 1 j‖ :=
    ((div_le_iff₀ (hn _)).mp hl).trans
      (mul_le_mul_of_nonneg_left (node_decreasing.antitone (show j ≤ r-1 by omega)) hp)
  have hs := (lt_div_iff₀ (hn _)).mp hu
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp]
  exact weighted_energy_iff P ρ r hp hf hs

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.act_mode
#print axioms SuperZeta.UnitGrid31.act_residual
#print axioms SuperZeta.UnitGrid31.act_limit
#print axioms SuperZeta.UnitGrid31.scale_limit
#print axioms SuperZeta.UnitGrid31.term_factor
#print axioms SuperZeta.UnitGrid31.detected_zero
#print axioms SuperZeta.UnitGrid31.weighted_energy_iff
#print axioms SuperZeta.UnitGrid31.node_decreasing
#print axioms SuperZeta.UnitGrid31.weighted_interval
