import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stability of the smaller volume when each prime's real weight is
multiplied by a slightly different real number. The window may end anywhere. -/
namespace SuperZeta.CylinderWindowStability
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Classical

def support (p : ℕ) := Ioc (Real.log p) (Real.log (2*(p:ℝ)))

def score (P : Finset ℕ) (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  (∑ p ∈ P.filter (fun p => u ∈ support p), b p) * Real.exp (-(1/2:ℝ)*u)

theorem score_eq_pulses (P : Finset ℕ) (b : ℕ → ℝ) (u : ℝ) :
    score P b u = ∑ p ∈ P, (support p).indicator
      (fun t => b p * Real.exp (-(1/2:ℝ)*t)) u := by
  rw [score, Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : u ∈ support p <;> simp [hp]

private theorem slice_error (P : Finset ℕ) (b m : ℕ → ℝ) (h u : ℝ)
    (hb : ∀ p ∈ P, |b p| ≤ 2*Real.log p)
    (hm : ∀ p ∈ P, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (hu : 4*Real.pi ≤ Real.exp u) :
    |score P (fun p => b p * m p) u - score P b u| ≤
      (16*Real.pi*|h|) * (u*Real.exp (-(1/2:ℝ)*u)) := by
  let x := Real.exp u
  let S := P.filter (fun p => u ∈ support p)
  have xp : 0 < x := Real.exp_pos u
  have hπ := Real.pi_pos
  change 4*Real.pi ≤ x at hu
  have upos : 0 ≤ u := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_zero]
    change 1 ≤ x
    linarith [Real.two_le_pi]
  have locations (p : ℕ) (hp : p ∈ S) :
      1 ≤ p ∧ (p:ℝ) < x ∧ x/2 ≤ (p:ℝ) := by
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hp).2
    have pn : p ≠ 0 := by
      rintro rfl
      simp at hl hr
      linarith
    have pp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero pn
    have two : (0:ℝ) < 2*p := by positivity
    exact ⟨by omega,
      (Real.log_lt_iff_lt_exp pp).mp hl, by
        have H := (Real.le_log_iff_exp_le two).mp hr
        dsimp [x]; linarith⟩
  have card : (S.card:ℝ) ≤ x := by
    have sub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(locations p hp).1, Nat.le_floor (locations p hp).2.1.le⟩
    have hc := Finset.card_le_card sub
    rw [Nat.card_Icc] at hc
    have H : S.card ≤ ⌊x⌋₊ := by omega
    exact (Nat.cast_le.mpr H).trans (Nat.floor_le xp.le)
  let B := (2*u) * (8*Real.pi*|h|/x)
  have bpos : 0 ≤ B := by dsimp [B]; positivity
  have atom (p : ℕ) (hp : p ∈ S) : |b p*m p - b p| ≤ B := by
    obtain ⟨hp1,hlo,hhi⟩ := locations p hp
    have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hpP := (Finset.mem_filter.mp hp).1
    have logle := ((Real.log_lt_iff_lt_exp pp).2 hlo).le
    have mark : |m p-1| ≤ 8*Real.pi*|h|/x := by
      calc _ ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)) := hm p hpP (by linarith)
           _ ≤ (2*|h|)*(Real.pi/(x/4)) :=
               mul_le_mul_of_nonneg_left
                 (div_le_div_of_nonneg_left hπ.le (by positivity) (by linarith)) (by positivity)
           _ = _ := by ring
    rw [show b p*m p-b p = b p*(m p-1) by ring, abs_mul]
    exact mul_le_mul ((hb p hpP).trans (by linarith)) mark (abs_nonneg _) (by positivity)
  have total : |∑ p ∈ S, (b p*m p-b p)| ≤ 16*Real.pi*|h| * u := by
    calc _ ≤ ∑ p ∈ S, |b p*m p-b p| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ _p ∈ S, B := Finset.sum_le_sum atom
         _ = (S.card:ℝ)*B := by simp
         _ ≤ x*B := mul_le_mul_of_nonneg_right card bpos
         _ = _ := by dsimp [B]; field_simp [xp.ne']; ring
  unfold score
  rw [← sub_mul, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right total (Real.exp_pos _).le).trans_eq (by ring)

private theorem score_integrable (P : Finset ℕ) (b : ℕ → ℝ) {U V : ℝ} (hle : U ≤ V) :
    IntegrableOn (score P b) (Ioc U V) := by
  rw [funext (score_eq_pulses P b)]
  have each (p : ℕ) : IntegrableOn ((support p).indicator
      (fun t : ℝ => b p * Real.exp (-(1/2:ℝ)*t))) (Ioc U V) := by
    apply Integrable.indicator _ measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      ((by fun_prop : Continuous (fun t : ℝ => b p * Real.exp (-(1/2:ℝ)*t))).intervalIntegrable U V)
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    simp only [Finset.sum_insert hp]
    exact (each p).add ih

def smaller (g : ℝ → ℝ) (U V : ℝ) : ℝ :=
  min (∫ u in Ioc U V, max (g u) 0) (∫ u in Ioc U V, max (-g u) 0)

private theorem envelope_integral {U V : ℝ} (hU : 0 ≤ U) (hle : U ≤ V) :
    (∫ u in Ioc U V, u*Real.exp (-(1/2:ℝ)*u)) ≤ 2*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let F := fun u : ℝ => -2*(u+2)*Real.exp (-(1/2:ℝ)*u)
  have hd (u : ℝ) : HasDerivAt F (u*Real.exp (-(1/2:ℝ)*u)) u := by
    have hlin := (hasDerivAt_id u).const_mul (-(1/2:ℝ))
    have hprod := (((hasDerivAt_id u).add_const 2).const_mul (-2:ℝ)).mul hlin.exp
    exact hprod.congr_deriv (by dsimp; ring)
  rw [← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous (fun u : ℝ => u * Real.exp (-(1/2:ℝ)*u))).intervalIntegrable U V)]
  have H : 0 ≤ (V+2)*Real.exp (-(1/2:ℝ)*V) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  dsimp [F]
  linarith

/-- The upper bound depends on the lower endpoint only. Positive and
negative masses are compared after the primes in each slice are summed. -/
theorem window_stability (P : Finset ℕ) (b m : ℕ → ℝ) (h U V : ℝ)
    (hb : ∀ p ∈ P, |b p| ≤ 2*Real.log p)
    (hm : ∀ p ∈ P, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (hl : 4*Real.pi ≤ Real.exp U) (hle : U ≤ V) :
    |smaller (score P (fun p => b p*m p)) U V - smaller (score P b) U V| ≤
      32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let f := score P (fun p => b p*m p)
  let g := score P b
  let K := 16*Real.pi*|h|
  have kpos : 0 ≤ K := by dsimp [K]; positivity
  have upos : 0 ≤ U := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_zero]
    linarith [Real.two_le_pi]
  have hi := score_integrable P (fun p => b p*m p) hle
  have hj := score_integrable P b hle
  have hc : IntegrableOn (fun u : ℝ => K*(u*Real.exp (-(1/2:ℝ)*u))) (Ioc U V) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      ((by fun_prop : Continuous (fun u : ℝ => K*(u*Real.exp (-(1/2:ℝ)*u)))).intervalIntegrable U V)
  have side (F G : ℝ → ℝ) (iF : IntegrableOn F (Ioc U V)) (iG : IntegrableOn G (Ioc U V))
      (he : ∀ u, |F u-G u| = |f u-g u|) :
      |(∫ u in Ioc U V, max (F u) 0) - ∫ u in Ioc U V, max (G u) 0| ≤
        32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U) := by
    have i₁ := iF.pos_part
    have i₂ := iG.pos_part
    rw [← integral_sub i₁ i₂, ← Real.norm_eq_abs]
    calc _ ≤ ∫ u in Ioc U V, ‖max (F u) 0 - max (G u) 0‖ := norm_integral_le_integral_norm _
         _ ≤ ∫ u in Ioc U V, K*(u*Real.exp (-(1/2:ℝ)*u)) := by
           apply integral_mono_ae (i₁.sub i₂).norm hc
           apply (ae_restrict_iff' measurableSet_Ioc).2
           apply Filter.Eventually.of_forall
           intro u hu
           change |max (F u) 0 - max (G u) 0| ≤ _
           have H := abs_max_sub_max_le_max (F u) 0 (G u) 0
           rw [sub_self, abs_zero, max_eq_left (abs_nonneg (F u-G u)), he] at H
           exact H.trans (slice_error P b m h u hb hm (hl.trans (Real.exp_le_exp.mpr hu.1.le)))
         _ ≤ K*(2*(U+2)*Real.exp (-(1/2:ℝ)*U)) := by
           rw [integral_const_mul]
           exact mul_le_mul_of_nonneg_left (envelope_integral upos hle) kpos
         _ = _ := by dsimp [K]; ring
  have h₁ := side f g hi hj (fun _ => rfl)
  have h₂ := side (fun u => -f u) (fun u => -g u) hi.neg hj.neg (fun u => by
    rw [neg_sub_neg, abs_sub_comm])
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h₁ h₂)

/-- The interval length can grow arbitrarily while this upper bound tends to zero. -/
theorem error_tends_to_zero (h : ℝ) :
    Tendsto (fun U : ℝ => 32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun U : ℝ => U*Real.exp (-(1/2:ℝ)*U)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)
  have h₀ : Tendsto (fun U : ℝ => Real.exp (-(1/2:ℝ)*U)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1/2) (by norm_num)
  have ht := (h₁.add (h₀.const_mul 2)).const_mul (32*Real.pi*|h|)
  simpa only [mul_zero, add_zero, mul_add, add_mul, mul_assoc] using ht

end
end SuperZeta.CylinderWindowStability
#print axioms SuperZeta.CylinderWindowStability.window_stability
#print axioms SuperZeta.CylinderWindowStability.error_tends_to_zero
