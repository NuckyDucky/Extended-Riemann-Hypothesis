import CylinderCeiling
import OrbitLow
import OrbitHigh

/-!
# A vanishing upper bound for gain per lane

Following CylinderCeiling and OpenAI math's Activation/Theorem.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. Use the same reduction
and conjugation identities. Installing low sensors adds at most 1/m per lane
above the charge. The high sensors and extraction each have an independent
error tolerance.
-/
namespace FieldTarget.OrbitCeiling
open Real NumberField Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes OAI.NumberTheory.Transcendence.Tensor
open private conjugate_view height_range reduction from CylinderCeiling

theorem lane_budget {center charge low high final lanes m ε : ℝ}
    (hn : 0 < lanes) (hm : 1/m ≤ ε/3)
    (hl : low ≤ center + charge + lanes/m)
    (hh : high ≤ low + ε/3 * lanes)
    (hx : final ≤ high + lanes * (ε/3)) :
    (final - center - charge) / lanes ≤ ε := by
  have hs := mul_le_mul_of_nonneg_left hm hn.le
  rw [mul_one_div] at hs
  rw [div_le_iff₀ hn]
  linarith only [hs,hl,hh,hx]

/-- The scale is selected before the Galois element, view and lane count. -/
theorem estimate [Extraction.Law] [Mask.Law] [Sensors.Law] [Gain.Law]
    (tr : Transfer.Theorem)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hf : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain (H.restrict i) J V lows y ≤ ε := by
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨D, hD, stage⟩ := OrbitHigh.extend K cheb Q.q sa C 2 2 hδ
  have extract := Extraction.Law.extract K (Q.c + C) D (ε/3)
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le hδ
  have tiny : Tendsto (fun s => 1 / (s.m : ℝ)) (Scale.large Q.q sa) (𝓝 0) :=
    tendsto_const_nhds.div_atTop Scale.tendsto_m_real
  filter_upwards [OrbitLow.install tr Q sa C 1, stage, Scale.tendsto_m_real.eventually cheb.auxPrime,
    Scale.tendsto_m.eventually extract, tiny.eventually (ge_mem_nhds hδ)]
    with s install extend aux readout hm
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := reduction hf ρ
  obtain ⟨h0, hw⟩ := height_range (Q := Q) s C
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
  rw [pow_one] at hS
  change _ ≤ H.center V + _ + _ at hS
  exact lane_budget (by exact_mod_cast NeZero.pos n) hm hS hT hread

/-- One price pair works for every positive tolerance and all fixed parameters. -/
theorem prices (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain H J V lows y ≤ ε := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  obtain ⟨H, hf⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := reduction (hf i) Q.res
  exact ⟨H.restrict i, J, estimate Transfer.transfer cheb Q H i (hf i) J hJ⟩

/-- Any fixed positive gain margin suffices for simultaneous exclusion. -/
theorem exclusion (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → ε < gain H J V lows y →
      ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,J,h⟩ := prices K cheb Q
  refine ⟨H,J,fun sa C ε hε => ?_⟩
  filter_upwards [h sa C ε hε] with s cap
  intro E _ _ ι _ n _ V lows y adm hgain g hg
  exact hgain.not_ge (cap g hg adm)

end FieldTarget.OrbitCeiling

#print axioms FieldTarget.OrbitCeiling.lane_budget
#print axioms FieldTarget.OrbitCeiling.estimate
#print axioms FieldTarget.OrbitCeiling.prices
#print axioms FieldTarget.OrbitCeiling.exclusion
