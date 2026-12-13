import ChannelBounds

namespace CylinderBand.Twelve
open PrimeHorn Real MeasureTheory Set Filter CylinderBand.Order CylinderBand.Sieve
noncomputable section

def totalPower (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (s : Bool) (x : ℝ) :=
  exp x * ∑ k, (channel (sieveState P T a z s x) k)^2

theorem correct_power (P : PlaceChoices) {T a x : ℝ} (ht : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hx : x ≤ 11/10*T) (z : Label → ℝ) (s : Bool) :
    pathCost P (cutoff T) z s x ≤
      totalPower P T a z s x / 12 + 48*(4*T^2*exp (-(13/50*T))) := by
  have hp := mul_le_mul_of_nonneg_left
    (norm_diff (sieveState P T a z s x) (errorVec P T a x s)) (exp_pos x).le
  have hid : (fun i => sieveState P T a z s x i - errorVec P T a x s i) =
      state P (cutoff T) z s x := by funext i; simp [sieveState]
  rw [hid] at hp
  rw [pathCost,rotors_eq,totalPower,parseval]
  linarith only [hp,vector_sq P ht ha hx s]

/-- A finite estimate on every cutoff H, with the actual polynomial
times exponential cost of the omitted powers retained. -/
theorem mean_bound (P : PlaceChoices) (H : ℕ) {T R l : ℝ} (ht : 0 ≤ T)
    (hr : 0 ≤ R) (hl : 0 ≤ l) (ha : 9/10*T ≤ T-2*R) (hb : T+2*R+l ≤ 11/10*T)
    (z : Label → ℝ) (f : ℝ → ℝ)
    (hi : IntegrableOn f (Icc (T-2*R) (T+2*R+l)))
    (hf : ∀ x ∈ Icc (T-2*R) (T+2*R+l), ∀ s,
      totalPower P T (T-2*R) z s x ≤ f x) :
    test P (cutoff T) H T R l ≤
      (∫ x in Icc (T-2*R) (T+2*R+l), f x)/3 +
      192*(4*R+l)*(4*T^2*exp (-(13/50*T))) := by
  let d := 48*(4*T^2*exp (-(13/50*T)))
  let F := fun x => (1/12:ℝ)*f x + d
  have hc : IntegrableOn (fun _ => d) (Icc (T-2*R) (T+2*R+l)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hmul := hi.const_mul (1/12:ℝ)
  have hF : IntegrableOn F (Icc (T-2*R) (T+2*R+l)) := hmul.add hc
  have h (x) (hx : x ∈ Icc (T-2*R) (T+2*R+l)) (s) : pathCost P (cutoff T) z s x ≤ F x := by
    unfold F d
    linarith only [correct_power P ht ha (hx.2.trans hb) z s,hf x hx s]
  have hn : 0 ≤ ∫ x in Icc (T-2*R) (T+2*R+l), F x := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x hx
    refine le_trans ?_ (h x hx true)
    rw [pathCost,rotors_eq]
    exact mul_nonneg (exp_pos _).le (norm2_nonneg _)
  refine (test_le_joint P (cutoff T) H T R l).trans
    ((path_bound P _ z (a:=T-2*R) (b:=T+2*R) (by linarith) hl F hF h).trans ?_)
  have he : 2*(1+exp (-l)) ≤ 4 := by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hl)]
  refine (mul_le_mul_of_nonneg_right he hn).trans_eq ?_
  unfold F
  rw [integral_add hmul hc,integral_const_mul,setIntegral_const,
    volume_real_Icc_of_le (by linarith),smul_eq_mul]
  unfold d
  ring

theorem cofinal_mean (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t, ∃ (z : Label → ℝ) (f : ℝ → ℝ),
      IntegrableOn f (Icc (T-2*radius T δ) (T+2*radius T δ+l)) ∧
      (∀ x ∈ Icc (T-2*radius T δ) (T+2*radius T δ+l), ∀ s,
        totalPower P T (T-2*radius T δ) z s x ≤ f x) ∧
      B * (∫ x in Icc (T-2*radius T δ) (T+2*radius T δ+l), f x) ≤ 3/4*l^2*exp (2*δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_windows P hd hB hl
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp
    ((geometry (l:=l) hd hd').and (eventual_unit.and (absorb (B:=2*B) hd hl)))
  intro t
  obtain ⟨T,ht,z,f,hi,hf,hcost⟩ := h (max t t₀)
  obtain ⟨⟨hT,hr,ha,hb⟩,hu,he⟩ := h₀ T ((le_max_right _ _).trans ht)
  refine ⟨T,(le_max_left _ _).trans ht,?_⟩
  have ht0 : 0 ≤ T := by linarith
  have hw : (4*radius T δ+l)*(4*T^2*exp (-(13/50*T))) ≤ T*exp (δ*T) :=
    mul_le_mul (by linarith) (hu.trans (one_le_exp (mul_nonneg hd.le ht0))) (by positivity) ht0
  have h₁ := mul_le_mul_of_nonneg_left (mean_bound P 0 ht0 hr hl.le ha hb z f hi hf) hB.le
  linarith only [h₁,he,hcost,mul_le_mul_of_nonneg_left hw hB.le,
    mul_nonneg hB.le (mul_nonneg ht0 (exp_pos (δ*T)).le)]

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.correct_power
#print axioms CylinderBand.Twelve.mean_bound
#print axioms CylinderBand.Twelve.cofinal_mean
