/-
Adapted from OpenAI's Activation/Theorem.lean at commit
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
This version keeps the extraction tolerance free and chooses the scale
before the Galois element. The final test uses a single prescribed view.
-/
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-!
# A common ceiling for all Galois elements at a single scale

The two prices depend on the field and digit prime. Fixing a positive ε
then permits a scale threshold depending on the scale parameters, size
parameter and ε. No choice of Galois element enters that threshold.
-/

namespace FieldTarget.CylinderCeiling

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Tensor
open NumberField Real

/-- Low installation costs one unit per lane, high extension three more,
and extraction at most ε. Dividing by the lane count removes all three factors. -/
theorem lane_budget {center charge low high final lanes ε : ℝ} (hn : 0 < lanes)
    (hl : low ≤ center + charge + lanes)
    (hh : high ≤ low + 3 * lanes)
    (hx : final ≤ high + lanes * ε) :
    (final - center - charge) / lanes ≤ 4 + ε := by
  rw [div_le_iff₀ hn]
  linarith only [hl, hh, hx]

section

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E ι : Type} {n : ℕ}

private theorem conjugate_view [Finite ι] (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) (g : Gal(K/ℚ)) :
    V.withFinal lows (g • y) = V.withFinal lows y := by
  ext t e e'
  simp only [View.withFinal, View.rel_sup, View.rel_copy, funext_iff, Pi.smul_apply,
    smul_left_cancel_iff]

private theorem height_range {sa : ScaleParams} (s : Scale Q.q sa) (C : ℕ) :
    0 ≤ High.height s (Module.finrank ℚ K) C ∧
    High.height s (Module.finrank ℚ K) C ≤ (Q.c + C) * s.m := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  change 0 ≤ s.m * Q.c + C * √(log s.m) ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  constructor
  · have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))

private theorem reduction {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A}
    (hf : H.ProductFormulaAt i) {p : ℕ} [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) :
    ∃ J : ColdPrice (ZMod p), Extraction.IsReduction (H.global i) ρ J :=
  hf.exists_reduction ρ (ZMod.ringHom_surjective ρ)

end

/-- Quantitative comparison from the three sensor and extraction laws with
a specified global price and residue price. The same scale works for all g. -/
theorem estimate [Extraction.Law] (low : LowSensors.Law) (high : High.Law)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hf : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ 4 + ε := by
  obtain ⟨D, hD, stage⟩ := high K cheb Q.q sa C
  have extract := Extraction.Law.extract K (Q.c + C) D ε
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le hε
  filter_upwards [low Q sa C, stage, Scale.tendsto_m_real.eventually cheb.auxPrime,
    Scale.tendsto_m.eventually extract] with s install extend aux readout
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := reduction hf ρ
  obtain ⟨h0, hw⟩ := height_range (Q := Q) s C
  -- The auxiliary prime, reduction and height bounds are also common to all g.
  intro g excess E _ _ ι _ n _ V lows y adm
  obtain ⟨S, hS, hc, cover, cert⟩ := install (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨T, hST, small, hT⟩ := extend g excess p.val p.property.one_lt hp'
    H i hf V (g • y) S h0 hz hc (cert g)
  have hread := readout H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) small (fun j e => (hz j e).mono hw)
  rw [conjugate_view] at hread
  rw [gain, H.restrict_center]
  change _ ≤ H.center V + _ + _ at hS
  exact lane_budget (by exact_mod_cast NeZero.pos n) hS hT hread

/-- Choose both prices once, before fixing the scale parameters or tolerance. -/
theorem prices (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain H J V lows y ≤ 4 + ε := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  have low : LowSensors.Law := LowSensors.law Transfer.transfer
  have high : High.Law := High.law
  obtain ⟨H, hf⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := reduction (hf i) Q.res
  exact ⟨H.restrict i, J, estimate low high cheb Q H i (hf i) J hJ⟩

/-- A single prescribed configuration above the ceiling excludes every excess
on this scale. No further choice of configuration depends on g. -/
theorem exclude_at {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {sa : ScaleParams} {C : ℕ} {ε : ℝ}
    {s : Scale Q.q sa}
    (cap : ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
        {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
        Admissible Q s C V lows y → gain H J V lows y ≤ 4 + ε)
    {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (adm : Admissible Q s C V lows y) (hgain : 4 + ε < gain H J V lows y) :
    ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  fun g hg => hgain.not_ge (cap g hg adm)

/-- A common threshold above which the one-configuration test applies. -/
theorem exclusion (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → 4 + ε < gain H J V lows y →
      ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H, J, h⟩ := prices K cheb Q
  refine ⟨H, J, fun sa C ε hε => ?_⟩
  filter_upwards [h sa C ε hε] with s cap
  intro E _ _ ι _ n _ V lows y adm hgain
  exact exclude_at cap adm hgain

end FieldTarget.CylinderCeiling

#print axioms FieldTarget.CylinderCeiling.lane_budget
#print axioms FieldTarget.CylinderCeiling.estimate
#print axioms FieldTarget.CylinderCeiling.prices
#print axioms FieldTarget.CylinderCeiling.exclude_at
#print axioms FieldTarget.CylinderCeiling.exclusion
