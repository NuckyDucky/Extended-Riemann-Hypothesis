import OrderedEnergy

namespace CylinderBand.Order
open PrimeHorn Real MeasureTheory Set Filter
open scoped Asymptotics
noncomputable section

theorem path_ceiling (P : PlaceChoices) (N H : ℕ) (z : Label → ℝ) {T R l U : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ l) (hu : 0 ≤ U)
    (h : ∀ x ∈ Icc (T-2*R) (T+2*R+l), ∀ s, pathCost P N z s x ≤ U) :
    test P N H T R l ≤ 4*(4*R+l)*U := by
  refine (test_le_joint P N H T R l).trans ?_
  have hp := path_bound P N z (a:=T-2*R) (b:=T+2*R) (by linarith) hl (fun _ => U)
    (integrableOn_const measure_Icc_lt_top.ne) h
  rw [setIntegral_const,volume_real_Icc_of_le (by linarith),smul_eq_mul] at hp
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hl)
  linarith only [hp,mul_le_mul_of_nonneg_right he (show 0 ≤ (4*R+l)*U by positivity)]

theorem geometry {δ l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ 0 ≤ radius T δ ∧ 9/10*T ≤ T-2*radius T δ ∧
      T+2*radius T δ+l ≤ 11/10*T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*l)] with T ht hT
  have h0 : 0 ≤ T := by linarith
  have h1 := mul_le_mul_of_nonneg_right hd'.le h0
  have hr : 0 ≤ radius T δ := mul_nonneg (by positivity) (by linarith)
  have hr' : radius T δ ≤ T/100 := by
    unfold radius
    nlinarith only [h1,h0,mul_nonneg (sq_nonneg δ) h0]
  exact ⟨ht,hr,by linarith,by linarith⟩

theorem absorb {δ B l : ℝ} (hd : 0 < δ) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, B * (200*T*exp (δ*T)) ≤ l^2/2 * exp (2*δ*T) := by
  have little : (fun t : ℝ => 200*B*t) =o[atTop] fun t => exp (δ*t) := by
    simpa using (isLittleO_rpow_exp_pos_mul_atTop 1 hd).const_mul_left (200*B)
  filter_upwards [little.bound (show 0 < l^2/2 by positivity)] with T ht
  have h : 200*B*T ≤ l^2/2 * exp (δ*T) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using ht)
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (δ*T)).le
  rw [mul_assoc (l^2/2),← exp_add,show δ*T+δ*T=2*δ*T by ring] at hh
  linarith only [hh]

def Good (P : PlaceChoices) (δ B l T : ℝ) : Prop :=
  ∀ i ∈ labels, ∀ L : Set ℝ, MeasurableSet L →
    L ⊆ Icc (-radius T δ) (radius T δ) → volume.real L ≤ B →
    ∀ v : ℝ, -radius T δ ≤ v → v+l ≤ radius T δ →
      ∃ u ∈ Icc v (v+l), decoded (sample (cutoff T)) P i.1 i.2 (bandWeight T u L)
        < B*(1/24)+gap T (radius T δ) δ

/-- A cofinal prefix estimate, with a common offset vector on each scale,
implies the joint test for every H. -/
theorem path_test (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop, ∀ z : Label → ℝ,
      (∀ x ∈ Icc (T-2*radius T δ) (T+2*radius T δ+l), ∀ s,
        pathCost P (cutoff T) z s x ≤ 50*exp (δ*T)) →
      ∀ H, B * test P (cutoff T) H T (radius T δ) l ≤ l^2/2 * exp (2*δ*T) := by
  filter_upwards [geometry (l:=l) hd hd',absorb (B:=B) hd hl] with T ht hT
  intro z hz H
  have hw : 4*radius T δ + l ≤ T := by linarith [ht.1,ht.2.2.1,ht.2.2.2]
  refine le_trans (mul_le_mul_of_nonneg_left
    (path_ceiling P _ H z ht.2.1 hl.le (by positivity) hz) hB.le) (le_trans ?_ hT)
  exact mul_le_mul_of_nonneg_left (by
    linarith only [mul_le_mul_of_nonneg_right hw (exp_pos (δ*T)).le]) hB.le

theorem cofinal_path (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t, ∃ z : Label → ℝ,
      ∀ x ∈ Icc (T-2*radius T δ) (T+2*radius T δ+l), ∀ s,
        pathCost P (cutoff T) z s x ≤ 50*exp (δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_windows P hd hB hl
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (path_test P hd hd' hB hl)
  intro t
  obtain ⟨T,hT,z,hz⟩ := h (max t t₀)
  exact ⟨T,(le_max_left _ _).trans hT,h₀ T ((le_max_right _ _).trans hT) z hz 0⟩

end
end CylinderBand.Order
#print axioms CylinderBand.Order.path_ceiling
#print axioms CylinderBand.Order.geometry
#print axioms CylinderBand.Order.absorb
#print axioms CylinderBand.Order.path_test
#print axioms CylinderBand.Order.cofinal_path
