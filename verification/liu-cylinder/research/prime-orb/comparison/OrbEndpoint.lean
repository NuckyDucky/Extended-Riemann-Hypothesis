import BridgeFirst

/-!
# The exact length and the endpoint exponent

The extraction temperature can vary after the output is fixed. Passing
to the limit removes its whole fee. The estimates retain the measured log
length rather than replacing it at the outset by its regularity guarantee.
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {q d : ℕ} {s : Scale q P} {x : ℝ}

theorem remove_fee {m b τ : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t →
      x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) + 5*exp (-t) + 1/50*exp (-t)) :
    x ≤ 1/m + 1/b^39 + 3/2*exp (-τ) := by
  have ev := (eventually_ge_atTop (1:ℝ)).mono h
  have lim := tendsto_exp_neg_atTop_nhds_zero
  have bound := ge_of_tendsto
    ((tendsto_const_nhds.add (lim.const_mul 5)).add (lim.const_mul (1/50))) ev
  simpa using bound

def tariff {q : ℕ} {P : ScaleParams} (s : Scale q P) (d : ℕ) (E : ℝ) :=
  1/(s.m:ℝ) + 1/(s.b:ℝ)^39 + 3/2 * exp (-slack s d E)

theorem residual (hd : 0 < d) (he : 0 ≤ E) (s : Scale q P) :
    tariff s d E ≤ (3/2 + 2/(s.b:ℝ)^37)*exp (-slack s d E) := by
  have bp : (0:ℝ) < s.b := by exact_mod_cast s.b_pos
  have hb : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  have hm : (s.b:ℝ)^39 ≤ s.m := by
    rw [s.m_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ hb (by have := P.J_large; omega)
  have hv : 1/(s.m:ℝ) ≤ 1/(s.b:ℝ)^39 :=
    one_div_le_one_div_of_le (by positivity) hm
  have h : 1/(s.b:ℝ)^2 ≤ exp (-slack s d E) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    norm_num
    exact slack_le hd he
  have scale : 2/(s.b:ℝ)^37*(1/(s.b:ℝ)^2) = 2/(s.b:ℝ)^39 := by
    field_simp
  have hc := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/(s.b:ℝ)^37 by positivity)
  rw [scale,show 2/(s.b:ℝ)^39 = 1/(s.b:ℝ)^39 + 1/(s.b:ℝ)^39 by ring] at hc
  unfold tariff
  rw [add_mul]
  linarith only [hv,hc]

theorem by_length (s : Scale q P) (d : ℕ) (E : ℝ) :
    exp (-slack s d E) ≤ exp (E + 4*d + 13) * (s.m:ℝ)^(-(P.c^2/d)) := by
  have b := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at b
  rw [Real.rpow_def_of_pos (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ)),← exp_add]
  apply exp_le_exp.mpr
  unfold slack
  linarith only [b]

variable [IsGalois ℚ K]

/-- Uniform in the overhead E. The threshold can be as low as the
measured demand. Here the standard excess supplies b, which suffices. -/
theorem measured (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y → ∀ E : ℝ, 0 ≤ E →
          0 ≤ slack s (Module.finrank ℚ K) E →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤ tariff s (Module.finrank ℚ K) E := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  filter_upwards [ready Q P (C+1), demand_fits Q.q P hd (C+1)] with s ok fits
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm E he hs narrow
  unfold tariff
  apply remove_fee
  intro t ht
  obtain ⟨w⟩ := analytic_area Q (j := 1) ok g he hs
    ((area_debit ok.tall hd he hs).trans fits)
    (by rw [slack_exact s hd]; exact band_volume high) H i hPF adm narrow t ht
  have ub := w.joint hred (fun l j => y j l) (fun _ _ h => funext h)
  rw [priceBound,pow_one] at ub
  exact ub

/-- An explicit finite error, with the endpoint exponent and fixed width offset. -/
theorem endpoint (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) (E : ℝ) (he : 0 ≤ E) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y →
          (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) →
          gain (H.restrict i) J V a y ≤
            (3/2 + 2/(s.b:ℝ)^37) * exp (E + 4*(Module.finrank ℚ K:ℝ) + 13) *
              (s.m:ℝ)^(-(P.c^2/Module.finrank ℚ K)) := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hc := P.c_pos
  have hpos : 0 < P.c^2/(d:ℝ) := by positivity
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have late := (tendsto_log_atTop.comp m).eventually
    (eventually_ge_atTop ((E + 4*d + 13)/(P.c^2/d)))
  filter_upwards [measured Q P C, late] with s ub size
  intro g high A _ _ H i hPF J hred L _ _ ι _ n _ V a y adm narrow
  have bound := (div_le_iff₀ hpos).mp (show (E + 4*d + 13)/(P.c^2/d) ≤ log s.m from size)
  have len := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at len
  have hs : 0 ≤ slack s d E := by unfold slack; linarith only [bound,len]
  refine (ub g high H i hPF J hred adm E he hs narrow).trans ((residual hd he s).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by_length s d E) (by positivity)

#print axioms remove_fee
#print axioms residual
#print axioms by_length
#print axioms measured
#print axioms endpoint
end PrimeOrb.Compare
end
