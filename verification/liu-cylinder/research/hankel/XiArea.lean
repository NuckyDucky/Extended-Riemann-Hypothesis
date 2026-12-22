import XiWindow

noncomputable section
namespace XiTail
open Real MeasureTheory Set Filter FieldTarget.NewtonReview

def AreaWindows (g : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ η : ℝ, 0 < η → ∀ B : ℝ, ∃ U ≥ B,
    (∫ u in Icc U (3*U/2), max (g u) 0 * exp (-θ*u)) ≤ exp (η*U)

private theorem density_cont {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    Continuous (fun u => max (g u) 0 * exp (-θ*u)) :=
  (hg.max continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem areaUnit {g : ℝ → ℝ} (hg : Continuous g) (h : AreaWindows g)
    {θ : ℝ} (ht : 1/2 < θ) (ht' : θ < 1) (B : ℝ) :
    ∃ U ≥ B, (∫ u in Icc U (3*U/2), max (g u) 0 * exp (-θ*u)) ≤ 1 := by
  let t := (θ+1/2)/2
  let η := θ-t
  have hp : 0 < η := by unfold η t; linarith
  obtain ⟨U,hU,hw⟩ := h t (by unfold t; linarith) (by unfold t; linarith) η hp B
  refine ⟨U,hU,?_⟩
  calc
    _ ≤ ∫ u in Icc U (3*U/2), exp (-(η*U)) * (max (g u) 0 * exp (-t*u)) := by
      refine setIntegral_mono_on ((density_cont hg θ).integrableOn_Icc)
        ((density_cont hg t).integrableOn_Icc.const_mul _) measurableSet_Icc ?_
      intro u hu
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        have he := mul_le_mul_of_nonneg_left hu.1 hp.le
        unfold η at *
        linarith)) (le_max_right _ _)
    _ ≤ 1 := by
      rw [integral_const_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      exact hw

private theorem innerArea (m : ℕ) {a θ u x : ℝ} (hr : 0 < a-θ) (hu : 0 ≤ u) :
    x * W m a u ≤ max x 0 * exp (-θ*u) / (a-θ)^m := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hr.le hu) m
  apply (mul_le_mul_of_nonneg_right (le_max_left x 0)
    (show 0 ≤ W m a u by unfold W; positivity)).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (((a-θ)*u)^m / (m.factorial:ℝ)) * exp (-(a*u)) := by
      unfold W
      rw [mul_pow]
      ring
    _ ≤ exp ((a-θ)*u) * exp (-(a*u)) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = exp (-θ*u) := by rw [← exp_add]; congr 1; ring

private theorem envelopeArea {g : ℝ → ℝ} {C a θ U u : ℝ} (m : ℕ)
    (ha : 1000 ≤ a) (hR : 0 < a-θ) (hC : 0 ≤ C)
    (h₁ : 6/5*a*U ≤ m) (h₂ : (m:ℝ) ≤ 13/10*a*U)
    (hc : ∀ u : ℝ, 0 < u → g u ≤ C * exp (2*u))
    (hu : 0 < u) :
    g u * W m a u ≤ (Icc U (3*U/2)).indicator (fun v => max (g v) 0 * exp (-θ*v) / (a-θ)^m) u +
      C*exp (m*(1/12))*W m (a-2+a/10) u + C*exp (m*(-3/26))*W m (a-2-a/10) u := by
  have hpos (t : ℝ) : 0 ≤ W m t u := by unfold W; positivity
  have p : 0 ≤ (Icc U (3*U/2)).indicator
      (fun v => max (g v) 0 * exp (-θ*v) / (a-θ)^m) u :=
    Set.indicator_nonneg (fun v _ => by positivity) _
  have q := mul_nonneg (mul_nonneg hC (exp_pos (m*(1/12))).le) (hpos (a-2+a/10))
  have r := mul_nonneg (mul_nonneg hC (exp_pos (m*(-3/26))).le) (hpos (a-2-a/10))
  have hp : 0 < a := by linarith
  rcases lt_or_ge u U with hl|hl
  · apply le_trans _ (le_add_of_le_of_nonneg (le_add_of_nonneg_left p) r)
    apply bump _ hu.le hC
    apply (hc _ hu).trans
    gcongr
    nlinarith [mul_lt_mul_of_pos_left hl hp]
  rcases lt_or_ge (3*U/2) u with hr|hr
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg p q))
    apply bump _ hu.le hC
    apply (hc _ hu).trans
    gcongr
    nlinarith [mul_lt_mul_of_pos_left hr hp]
  · apply le_trans _ (le_add_of_le_of_nonneg (le_add_of_nonneg_right q) r)
    rw [Set.indicator_of_mem (show u ∈ Icc U (3*U/2) from ⟨hl,hr⟩)]
    exact innerArea m hR hu.le

theorem boundArea {g : ℝ → ℝ} {C a θ U : ℝ} (m : ℕ)
    (ha : 1000 ≤ a) (ht : 1/2 < θ) (ht' : θ < 1) (hg : Continuous g) (hU : 0 < U) (hC : 0 ≤ C)
    (h₁ : 6/5*a*U ≤ m) (h₂ : (m:ℝ) ≤ 13/10*a*U)
    (hc : ∀ u : ℝ, 0 < u → g u ≤ C * exp (2*u))
    (hw : (∫ u in Icc U (3*U/2), max (g u) 0 * exp (-θ*u)) ≤ 1) :
    moment g a m ≤ (1+2*C)/(a-θ)^m := by
  have hR : 0 < a-θ := by linarith
  have hL : 0 < a-2+a/10 := by linarith
  have hH : 0 < a-2-a/10 := by linarith
  by_cases hi : IntegrableOn (fun u => g u * W m a u) (Ioi 0)
  · have hsub : Icc U (3*U/2) ⊆ Ioi (0:ℝ) := fun _ hu => lt_of_lt_of_le hU hu.1
    have h0 : IntegrableOn ((Icc U (3*U/2)).indicator
        (fun v => max (g v) 0 * exp (-θ*v) / (a-θ)^m)) (Ioi (0:ℝ)) := by
      rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
        inter_eq_self_of_subset_left hsub]
      exact (density_cont hg θ).integrableOn_Icc.div_const _
    have h1 := (intW m hL).const_mul (C*exp (m*(1/12)))
    have h2 := (intW m hH).const_mul (C*exp (m*(-3/26)))
    refine (integral_mono_ae hi ((h0.add h1).add h2)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        envelopeArea m ha hR hC h₁ h₂ hc (mem_Ioi.mp hu))).trans ?_
    rw [integral_add' (h0.add h1) h2,integral_add' h0 h1]
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub,integral_div]
    simp only [integral_const_mul,value m hL,value m hH]
    obtain ⟨hl,hh⟩ := cheap ha ht ht' m
    rw [show (1+2*C)/(a-θ)^m = 1/(a-θ)^m+C*(1/(a-θ)^m)+C*(1/(a-θ)^m) by ring]
    simp only [mul_assoc]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right hw (by positivity))
      (mul_le_mul_of_nonneg_left hl hC)) (mul_le_mul_of_nonneg_left hh hC)
  · unfold moment
    rw [integral_undef hi]
    positivity

theorem ordersArea (g : ℝ → ℝ) (hg : Continuous g) (C : ℝ) (hC : 0 ≤ C)
    (hmax : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * exp (2*u)) (h : AreaWindows g)
    (θ a : ℝ) (ht : 1/2 < θ) (ht' : θ < 1) (ha : 1000 ≤ a) :
    Xi.Readings (moment g a) (a-θ) := by
  have hc (u : ℝ) (hu : 0 < u) := (le_abs_self (g u)).trans (hmax u hu.le)
  choose U hlo hwin using fun n : ℕ => areaUnit hg h ht ht' ((n:ℝ)+1)
  have hlow (n : ℕ) : (n:ℝ) ≤ U n := by linarith [hlo n]
  let k : ℕ → ℕ := fun n => ⌈5/4*a*U n⌉₊
  have aux (n : ℕ) : (1000:ℝ)*n ≤ a*U n := by
    have := hlow n
    gcongr
  have hk (n : ℕ) : 5/4*a*U n ≤ k n := Nat.le_ceil _
  have hu (n : ℕ) : 0 ≤ U n := le_trans (Nat.cast_nonneg _) (hlow n)
  refine ⟨k,tendsto_atTop_mono (fun n => show n ≤ k n by
    exact_mod_cast (show (n:ℝ) ≤ k n by linarith [hk n,aux n,Nat.cast_nonneg (α:=ℝ) n]))
      tendsto_id,fun j => ⟨1+2*C,?_⟩⟩
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have he : (j:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hkn : (k n:ℝ) < 5/4*a*U n + 1 := Nat.ceil_lt_add_one
    (mul_nonneg (by linarith) (hu n))
  apply boundArea _ ha ht ht' hg (show 0 < U n by linarith [hlo n, Nat.cast_nonneg (α:=ℝ) n]) hC _ _ hc (hwin n)
  · push_cast; linarith [hk n,aux n,Nat.cast_nonneg (α:=ℝ) j]
  · push_cast; linarith [aux n]

#print axioms areaUnit
#print axioms boundArea
#print axioms ordersArea
end XiTail
