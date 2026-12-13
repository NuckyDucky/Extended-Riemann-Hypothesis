import OrbitReadout
import CylinderCeiling
import OrbitUnitHigh
import OrbitLow

/-!
# A ceiling from two unit charges and one residue comparison

The sensor and conjugation steps follow OrbitCeiling and OpenAI math's
Activation/Theorem.lean, 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. Here low installation runs at k=0 and high extension at
unit tolerance. The readout uses a single pair of radii. The bound is
independent of the lane count and field automorphism. Taking the
auxiliary prime at the rescaled size r*m absorbs the output width
into the number of copies. Only the threshold depends on that width.
-/
namespace FieldTarget.OrbitPrices
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes OAI.NumberTheory.Transcendence.Tensor
open private conjugate_view height_range reduction from CylinderCeiling

/-- Universal price ceiling for fixed field and band parameters. -/
noncomputable def ceiling (K : Type) [Field K] [NumberField K] (sa : ScaleParams) : ℝ :=
  2 + (64 / min 1 sa.c + 1 / 50) * (1 + Module.finrank ℚ K * (1 + log 3))

theorem ceiling_eq (K : Type) [Field K] [NumberField K] (sa : ScaleParams) :
    ceiling K sa = 2 + OrbitReadout.cost K 1 (OrbitUnitHigh.site sa) := by
  unfold ceiling OrbitReadout.cost OrbitCatalyst.fee
  rw [abs_of_pos (OrbitUnitHigh.site_pos sa), OrbitUnitHigh.site_eq, finalSite,norm_smul,norm_axis]
  norm_num
  left
  ring

theorem bounded [Mask.Law] [Sensors.Law] [Gain.Law] (tr : Transfer.Theorem)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hf : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
        gain (H.restrict i) J V lows y ≤ ceiling K sa := by
  obtain ⟨r,hr⟩ := exists_nat_gt (Q.c + (C:ℝ))
  have hr' : 0 < r := by
    exact_mod_cast (add_pos_of_pos_of_nonneg Q.c_pos (Nat.cast_nonneg C)).trans hr
  have ht : Tendsto (fun s => r * s.m) (Scale.large Q.q sa) atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s.m hr') Scale.tendsto_m
  have stage := OrbitUnitHigh.extend K cheb Q.q sa C (2*(r:ℝ)^2) 2 (by norm_num : (0:ℝ) < 1)
  have read := OrbitReadout.fixed K 1 (OrbitUnitHigh.site sa) zero_le_one
  filter_upwards [OrbitLow.install tr Q sa C 0,stage,
    (tendsto_natCast_atTop_atTop.comp ht).eventually cheb.auxPrime,
    ht.eventually read] with s install extend aux readout
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := reduction hf ρ
  obtain ⟨h0, hw⟩ := height_range (Q := Q) s C
  have haux : log p.val ≤ 2 * (r:ℝ)^2 * (s.m:ℝ)^2 := by
    change log p.val ≤ 2 * ((↑(r*s.m):ℝ))^2 at hp'
    rwa [Nat.cast_mul,mul_pow,← mul_assoc] at hp'
  have hwidth : High.height s (Module.finrank ℚ K) C ≤ 1 * (↑(r*s.m):ℝ) := by
    rw [Nat.cast_mul,one_mul]
    exact hw.trans (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _))
  intro g excess E _ _ ι _ n _ V lows y adm
  obtain ⟨S, hS, hc, cover, cert⟩ := install (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨T, hST, small, hT⟩ := extend g excess p.val p.property.one_lt haux
    H i hf V (g • y) S h0 hz hc (cert g)
  have hread := readout H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) small (fun j e => (hz j e).mono hwidth)
  rw [conjugate_view] at hread
  rw [gain, H.restrict_center]
  rw [pow_zero,div_one] at hS
  change _ ≤ H.center V + _ + _ at hS
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  rw [ceiling_eq]
  linarith only [hS,hT,hread]

theorem prices (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain H J V lows y ≤ ceiling K sa := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨H, hf⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J,hJ⟩ := reduction (hf i) Q.res
  exact ⟨H.restrict i,J,bounded Transfer.transfer cheb Q H i (hf i) J hJ⟩

end FieldTarget.OrbitPrices

#print axioms FieldTarget.OrbitPrices.ceiling_eq
#print axioms FieldTarget.OrbitPrices.bounded
#print axioms FieldTarget.OrbitPrices.prices
