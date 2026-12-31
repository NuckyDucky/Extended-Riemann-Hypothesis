import DiskSeries31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinRootPeeling MellinFilter31

def Annulus (r : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ j < r, 1 < ρ * ‖node 1 j‖) ∧ ρ * ‖node 1 r‖ < 1

theorem modulus_order : StrictAnti (fun j : ℕ => ‖node 1 j‖) := by
  intro i j hij
  change ‖node 1 j‖ < ‖node 1 i‖
  rw [node_norm,node_norm,Real.exp_lt_exp,mul_one,mul_one]
  exact mul_lt_mul_of_pos_left (angle_order hij) (by norm_num)

theorem annulus_exists (r : ℕ) : ∃ ρ : ℝ, Annulus r ρ := by
  have hn (j : ℕ) : 0 < ‖node 1 j‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  cases r with
  | zero =>
    obtain ⟨ρ,hp,hu⟩ := exists_between (one_div_pos.mpr (hn 0))
    exact ⟨ρ,hp,by simp,(lt_div_iff₀ (hn _)).mp hu⟩
  | succ r =>
    have hs : 1 / ‖node 1 r‖ < 1 / ‖node 1 (r+1)‖ :=
      one_div_lt_one_div_of_lt (hn _) (modulus_order (Nat.lt_succ_self r))
    obtain ⟨ρ,hl,hu⟩ := exists_between hs
    have hp := (one_div_pos.mpr (hn _)).trans hl
    refine ⟨ρ,hp,?_,(lt_div_iff₀ (hn _)).mp hu⟩
    intro j hj
    exact ((div_lt_iff₀ (hn _)).mp hl).trans_le
      (mul_le_mul_of_nonneg_left (modulus_order.antitone (Nat.le_of_lt_succ hj)) hp.le)

theorem G_coherent {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ * ‖node 1 r‖ < 1) :
    G s q = G r q := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have h : ‖q‖ * ‖node 1 s‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (modulus_order.antitone hs) (norm_nonneg q)) hq
    exact (G_step s h).trans ih

theorem annulus_order {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    ρ < σ := by
  exact lt_of_mul_lt_mul_right (h.2.2.trans (g.2.1 r (Nat.lt_succ_self r))) (norm_nonneg _)

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.modulus_order
#print axioms SuperZeta.UnitGrid31.annulus_exists
#print axioms SuperZeta.UnitGrid31.G_coherent
#print axioms SuperZeta.UnitGrid31.annulus_order
