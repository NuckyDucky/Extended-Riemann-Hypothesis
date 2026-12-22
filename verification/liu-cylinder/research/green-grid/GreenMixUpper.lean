import GreenMixSum

/-! The order is chosen from the window before the signal and phase are known. -/
noncomputable section
namespace GreenMix
open Complex MeasureTheory Set Filter Deduction

theorem upper {δ : ℝ} (hd : 0 < δ) :
    ∃ σ : ℝ, 2 < σ ∧ ∀ B C θ : ℝ, 0 ≤ B → 0 ≤ C → 0 < θ → θ < 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ U : ℝ, 1 ≤ U → ∃ k : ℕ, U ≤ k ∧
        ∀ {g : ℝ → ℝ} {Φ : ℂ → ℂ}, Signal g Φ →
          (∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u)) →
          area g U ((1+δ)*U) ≤ C * Real.exp (θ*U) →
          ∀ (γ : ℝ) (η : ℂ), ‖η‖ ≤ 1 → read Φ σ γ η k ≤ M / (σ-θ)^k := by
  obtain ⟨σ,hσ,A,hA⟩ := landau_tails hd
  refine ⟨σ,hσ,fun B C θ hb hc ht ht' =>
    ⟨2*C + 2*B*|A|, by positivity, fun U hu => ?_⟩⟩
  obtain ⟨k,hk,htail⟩ := hA U hu
  refine ⟨k,hk,?_⟩
  intro g Φ hp hg harea γ η hη
  have hu0 : 0 < U := by linarith
  have hi (t : ℝ) : IntegrableOn (fun u => max (g u) 0 * Real.exp (-t*u))
      (Icc U ((1+δ)*U)) := by
    have hm : Continuous (fun u : ℝ => B * Real.exp (2*u) * Real.exp (-t*u)) := by fun_prop
    have hmeas := hp.meas
    refine Integrable.mono' hm.integrableOn_Icc (by fun_prop) ?_
    apply (ae_restrict_iff' measurableSet_Icc).2
    refine Eventually.of_forall fun u h => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hg u (hu0.le.trans h.1))
  have hdisc : (∫ u in Icc U ((1+δ)*U), max (g u) 0 * Real.exp (-θ*u)) ≤ C := by
    have hi0 : IntegrableOn (fun u => max (g u) 0) (Icc U ((1+δ)*U)) := by
      simpa using hi 0
    calc
      _ ≤ area g U ((1+δ)*U) * Real.exp (-θ*U) := by
        unfold area
        rw [← integral_mul_const]
        refine setIntegral_mono_on (hi θ) (hi0.mul_const _) measurableSet_Icc fun u h => ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr ht.le))) (le_max_right _ _)
      _ ≤ C * Real.exp (θ*U) * Real.exp (-θ*U) :=
        mul_le_mul_of_nonneg_right harea (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
  have h := landau_window_ineq (R := fun u => max (g u) 0) hp.meas hg hσ
    (by linarith : θ < σ) hu0 (hi θ) (fun _ _ => ⟨le_max_right _ _,le_max_left _ _⟩) k γ
  have hst : 0 < σ - θ := by linarith
  have ht' : A / σ^k ≤ |A| / (σ-θ)^k :=
    div_le_div₀ (abs_nonneg A) (le_abs_self A) (pow_pos hst k)
      (pow_le_pow_left₀ hst.le (by linarith) k)
  have h₁ := mul_le_mul_of_nonneg_left hdisc (by positivity : 0 ≤ 2 * (1 / (σ-θ)^k))
  have h₂ := mul_le_mul_of_nonneg_left (htail.trans ht') (by positivity : 0 ≤ 2*B)
  have hphase (z : ℂ) : (η * z).re ≤ ‖z‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hη
  unfold read
  refine (add_le_add le_rfl (hphase _)).trans ?_
  rw [hp.coeff k (s := (σ : ℂ) + γ * I) (by simpa using hσ),
    hp.coeff k (s := (σ : ℂ)) (by simpa using hσ)]
  rw [show (2*C + 2*B*|A|) / (σ-θ)^k = 2*(1/(σ-θ)^k)*C + 2*B*(|A|/(σ-θ)^k) by ring]
  linarith only [h,h₁,h₂]

#print axioms upper
end GreenMix

