import Growing31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinFilter31

def Energy (ρ : ℝ) (f : ℕ → ℂ) : Prop :=
  Summable (fun k : ℕ => ‖(ρ:ℂ)^k * f k‖^2)

theorem Energy.plus {ρ : ℝ} {f g : ℕ → ℂ} (hf : Energy ρ f) (hg : Energy ρ g) :
    Energy ρ (fun k => f k + g k) := by
  unfold Energy at *
  apply Summable.of_norm_bounded_eventually_nat ((hf.add hg).mul_left 2)
  refine Filter.Eventually.of_forall fun k => ?_
  simp only [Real.norm_of_nonneg (sq_nonneg _),mul_add]
  have ht := norm_add_le ((ρ:ℂ)^k * f k) ((ρ:ℂ)^k * g k)
  have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖(ρ:ℂ)^k * f k‖ - ‖(ρ:ℂ)^k * g k‖)]

theorem Energy.shift_mul {ρ : ℝ} {f : ℕ → ℂ} (hf : Energy ρ f) (hp : 0 < ρ)
    (i : ℕ) (a : ℂ) : Energy ρ (fun k => a*f (k+i)) := by
  have hz : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold Energy at *
  have ht := (summable_nat_add_iff i).mpr hf
  refine (ht.mul_left (‖a/(ρ:ℂ)^i‖^2)).congr ?_
  intro k
  rw [← mul_pow,← norm_mul,pow_add]
  congr 2
  field_simp

theorem Energy.filtered {ρ : ℝ} {f : ℕ → ℂ} (hf : Energy ρ f) (hp : 0 < ρ)
    (P : Polynomial ℂ) : Energy ρ (act P f) := by
  have h (m : ℕ) : Energy ρ (fun k => ∑ i ∈ Finset.range m, P.coeff i * f (k+i)) := by
    induction m with
    | zero => simp [Energy]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.plus (hf.shift_mul hp m (P.coeff m))
  exact h (P.natDegree+1)

theorem act_add (P : Polynomial ℂ) (f g : ℕ → ℂ) :
    act P (fun k => f k + g k) = fun k => act P f k + act P g k := by
  funext k
  simp only [act,mul_add,Finset.sum_add_distrib]

theorem perturb_iff (P : Polynomial ℂ) (f g : ℕ → ℂ) {ρ : ℝ} (hp : 0 < ρ)
    (hg : Energy ρ g) :
    Energy ρ (act P (fun k => f k + g k)) ↔ Energy ρ (act P f) := by
  rw [act_add]
  have he := hg.filtered hp P
  have hn : Energy ρ (fun k => -act P g k) := by
    simpa only [Nat.add_zero,neg_one_mul] using he.shift_mul hp 0 (-1)
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using h.plus hn
  · exact fun h => h.plus he

theorem perturbed_interval (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ) (g : ℕ → ℂ)
    (hr : 0 < r)
    (hl : 1 / ‖node 1 (r-1)‖ ≤ ρ) (hu : ρ < 1 / ‖node 1 r‖)
    (hg : Summable (fun k : ℕ => ‖(ρ:ℂ)^k * g k‖^2)) :
    Summable (fun k : ℕ => ‖(ρ:ℂ)^k * act P (fun l => data l + g l) k‖^2) ↔
      ∀ j < r, P.eval (node 1 j) = 0 := by
  have hp : 0 < ρ := (one_div_pos.mpr (norm_pos_iff.mpr
    (show node 1 (r-1) ≠ 0 from Complex.exp_ne_zero _))).trans_le hl
  exact (perturb_iff P data g hp hg).trans (weighted_interval P ρ r hr hl hu)

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.Energy.plus
#print axioms SuperZeta.UnitGrid31.Energy.shift_mul
#print axioms SuperZeta.UnitGrid31.Energy.filtered
#print axioms SuperZeta.UnitGrid31.act_add
#print axioms SuperZeta.UnitGrid31.perturb_iff
#print axioms SuperZeta.UnitGrid31.perturbed_interval
