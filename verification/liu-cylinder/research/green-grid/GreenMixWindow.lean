import GreenMixUpper
import GreenMixDelay

/-! The common lower test excludes small positive area uniformly in all convex mixtures. -/
noncomputable section
namespace GreenMix
open Complex MeasureTheory Set Filter
open private GreenMix.pos_int from GreenMixDelay

theorem obstruction {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) (Φ : ι → ℂ → ℂ)
    (hs : ∀ j ∈ S, Signal (g j) (Φ j)) {α R k : ℝ}
    (hα : 0 < α) (ha : α < 1) (hr : 1 < R) (hk : 0 < k) (hkr : k < R*α)
    (lower : ∀ σ : ℝ, 2 < σ → ∀ θ : ℝ, 0 < θ → θ < α →
      ∃ (A : ℂ → ℂ) (γ : ℝ) (η : ℂ), Delay A ∧ ‖η‖ ≤ 1 ∧
        ∀ j ∈ S, ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
          M < (σ - θ)^n * read (fun s => A s * Φ j s) σ γ η n) :
    ∀ᶠ a : ℝ in atTop, ∀ l : ι → ℝ, (∀ j ∈ S, 0 ≤ l j) → (∑ j ∈ S, l j) = 1 →
      Real.exp (k*a) < area (fun x => ∑ j ∈ S, l j * g j x) a (R*a) := by
  obtain ⟨r,hr₀,hrR⟩ := exists_between (max_lt hr ((div_lt_iff₀ hα).mpr hkr))
  obtain ⟨hr₁,hka⟩ := max_lt_iff.mp hr₀
  have hrp : 0 < r := by linarith
  let δ := R/r-1
  let θ := k/r
  have hd : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hrp).mpr (by simpa using hrR))
  have ht : 0 < θ := div_pos hk hrp
  have hta : θ < α := (div_lt_iff₀ hrp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hα).mp hka)
  obtain ⟨σ,hσ,hupper⟩ := upper hd
  obtain ⟨A,γ,η,hA,hη,hlower⟩ := lower σ hσ θ ht hta
  obtain ⟨T,C,hT,hC,he⟩ := hA.effect
  choose! b hb using fun j hj => (hs j hj).growth
  let B := ∑ j ∈ S, |b j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨M,_,hm⟩ := hupper (C*B) C θ (by positivity) hC.le ht (hta.trans ha)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ S,
      M+1 < (σ-θ)^n * read (fun s => A s * Φ j s) σ γ η n :=
    (eventually_all_finset S).mpr fun j hj => hlower j hj (M+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  choose! w hw using fun j hj => (he (hs j hj) (hb j hj)).imp fun _ h => h.1
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (N:ℝ),
    eventually_ge_atTop (T/(r-1))] with a ha1 haN haT
  intro l hl hl1
  by_contra! hsmall
  have ha0 : 0 ≤ a := by linarith
  have har : a ≤ r*a-T := by
    have := (div_le_iff₀ (by linarith : 0 < r-1)).mp haT
    nlinarith
  have hra : a ≤ r*a := by linarith
  have hg := signal_sum S g Φ hs l
  have hgB (u : ℝ) (hu : 0 ≤ u) :
      |∑ j ∈ S, l j * g j u| ≤ B * Real.exp (2*u) := by
    unfold B
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hle : l j ≤ 1 := (Finset.single_le_sum hl hj).trans_eq hl1
    rw [abs_mul,abs_of_nonneg (hl j hj)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans
      ((hb j hj u hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
  obtain ⟨v,hv,hvB,hvarea⟩ := he hg hgB
  have harea : area v (r*a) ((1+δ)*(r*a)) ≤ C * Real.exp (θ*(r*a)) := by
    rw [show (1+δ)*(r*a) = R*a by unfold δ; field_simp; ring,
      show θ*(r*a) = k*a by unfold θ; field_simp]
    have h := hvarea (r*a-T) (R*a) (ha0.trans har)
    rw [sub_add_cancel] at h
    refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hsmall) hC.le)
    exact setIntegral_mono_set (GreenMix.pos_int hg.meas hgB ha0)
      (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall fun _ hx =>
        ⟨har.trans hx.1,hx.2⟩)
  obtain ⟨n,hn,hup⟩ := hm (r*a) (ha1.trans hra)
  have hnN : N ≤ n := by exact_mod_cast haN.trans (hra.trans hn)
  have hu := hup hv hvB harea γ η hη
  have heq : (fun s => A s * ∑ j ∈ S, (l j : ℂ) * Φ j s) =
      (fun s => ∑ j ∈ S, (l j : ℂ) * (A s * Φ j s)) := by
    funext s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [heq, read_sum S w (fun j s => A s * Φ j s) hw l hσ γ η n] at hu
  have hpos : 0 < (σ-θ)^n := pow_pos (by linarith) _
  have hbound := (le_div_iff₀ hpos).mp hu
  rw [mul_comm,Finset.mul_sum] at hbound
  have hfinal : (M+1) ≤ M := by
    refine le_trans ?_ hbound
    calc
      M+1 = ∑ j ∈ S, l j * (M+1) := by rw [← Finset.sum_mul,hl1,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_left_comm ((σ-θ)^n)]
        exact mul_le_mul_of_nonneg_left (hN n hnN j hj).le (hl j hj)
  linarith only [hfinal]

#print axioms obstruction
end GreenMix

