import AxisBarrier
import AxisPriceFinite
import AxisResonance
import OrbitContext
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists

/-!
# A common scale for every compatible price and embedding

We move the price choices inside the scale quantifier in AxisBarrier.obstruct.
The sensor installation and conjugation arguments use OpenAI math,
Activation/Theorem and Activation/High/Bridge, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisCollision
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes OAI.NumberTheory.Transcendence.Tensor
open OrbitPrices AxisBarrier
open private conjugate_view height_range reduction from CylinderCeiling
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge

/-- The period bound and large-scale threshold are chosen before all prices. -/
theorem uniform [Mask.Law] [Sensors.Law] [Gain.Law] (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    (auxiliary : Split K) (Q : DigitPrime K)
    (sa : ScaleParams) (C : ℕ) :
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
    H.ProductFormulaAt i → ∀ (J : ColdPrice (ZMod Q.q)),
    Extraction.IsReduction (H.global i) Q.res J → ∀ g : Gal(K/ℚ),
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
        ceiling K sa < gain (H.restrict i) J V lows y →
        Locked s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) (Module.finrank ℚ K) C B := by
  obtain ⟨r,hr⟩ := exists_nat_gt (Q.c + (C:ℝ))
  have hr' : 0 < r := by
    exact_mod_cast (add_pos_of_pos_of_nonneg Q.c_pos (Nat.cast_nonneg C)).trans hr
  have ht : Tendsto (fun s => r * s.m) (Scale.large Q.q sa) atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s.m hr') Scale.tendsto_m
  refine ⟨2*(r:ℝ)^2,?_⟩
  have read := OrbitReadout.fixed K 1 (OrbitUnitHigh.site sa) zero_le_one
  filter_upwards [OrbitLow.install tr Q sa C 0,
    (tendsto_natCast_atTop_atTop.comp ht).eventually auxiliary,
    ht.eventually read] with s low aux readout
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  intro A _ _ H i hf J hJ
  obtain ⟨J', hJ'⟩ := reduction hf ρ
  obtain ⟨h0, hw⟩ := height_range (Q := Q) s C
  have haux : log p.val ≤ 2 * (r:ℝ)^2 * (s.m:ℝ)^2 := by
    change log p.val ≤ 2 * ((↑(r*s.m):ℝ))^2 at hp'
    rwa [Nat.cast_mul,mul_pow,← mul_assoc] at hp'
  have hwidth : High.height s (Module.finrank ℚ K) C ≤ 1 * (↑(r*s.m):ℝ) := by
    rw [Nat.cast_mul,one_mul]
    exact hw.trans (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _))
  intro g E _ _ ι _ n _ V lows y adm hgain
  let j := g⁻¹
  obtain ⟨S, hS, hc, cover, cert⟩ := low (H.global i) adm
  have hz (k : Fin n) (e : E) :
      WidthLE ((j • y) k e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height k e).map (MulSemiringAction.toRingHom _ _ j)
  have elig : ∀ k, High.Eligible s g V S ((j • y) k) := by
    intro k
    have aux : High.Eligible s j⁻¹ V S ((j • y) k) := cert j k
    rw [show j⁻¹ = g from inv_inv _] at aux
    exact aux
  refine ⟨_, step hf h0 hz hc elig, p.val, by exact_mod_cast p.property.one_lt, haux, ?_⟩
  intro hist cov
  by_contra! cost
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  change (High.install (High.shape (High.radius sa)) (j • y) S hist).bar V (H.global i) / n ≤
    S.bar V (H.global i) / n + 1 at cost
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at cost
  let T := High.install (High.shape (High.radius sa)) (j • y) S hist
  have hT : T.bar V (H.global i) ≤ S.bar V (H.global i) + 1 * n := cost
  have small : ∀ k, T.CoversSmall ((j • y) k) p.val (1 / 100) (OrbitUnitHigh.site sa) :=
    cov.install_covers _ _ (High.shape_small _) (fun _ _ => High.shape_high_core) _
  have hread := readout H i Q J hJ p.val ρ J' hJ' hp V lows (j • y) T
    (fun a => (cover a).mono (fun _ _ => High.install_has_old _ _ _)) small (fun j e => (hz j e).mono hwidth)
  rw [conjugate_view] at hread
  apply hgain.not_ge
  rw [gain, H.restrict_center]
  rw [pow_zero,div_one] at hS
  change _ ≤ H.center V + _ + _ at hS
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  rw [ceiling_eq]
  linarith only [hS,hT,hread]

variable {K : Type} [Field K] [NumberField K]

/-- A single successful test. Even the ambient field may depend on the scale. -/
def Hit (Q : DigitPrime K) {P : ScaleParams} (C : ℕ) (s : Scale Q.q P) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧
    Extraction.IsReduction (H.global i) Q.res J ∧
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ ceiling K P < gain (H.restrict i) J V lows y

attribute [local instance] readKnowledge

/-- It is enough to win once at each sufficiently large scale. -/
def Adaptive : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∃ Q : DigitPrime L,
    ∀ P : ScaleParams, ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P, Hit Q C s

/-- The existing digit construction supplies even a fixed pair over each field.
The receiver uses only the weaker adaptive conclusion. -/
theorem wins : Adaptive := by
  intro L _ _ _
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨Q,hq⟩ := hasDigitPrimes L 1000000
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨H,hf⟩ := AxisPrice.at_embedding i
  obtain ⟨J,hJ⟩ := reduction hf Q.res
  refine ⟨Q,fun P => ?_⟩
  obtain ⟨C,blocks⟩ := OrbitContext.from_circuits
    (AxisResonance.digit Q hq.le P (H.restrict i) J)
  refine ⟨C,?_⟩
  filter_upwards [blocks (ceiling L P + 1)] with s hs
  obtain ⟨f,E,_,_,ι,_,n,_,V,a,y,w,b⟩ := hs
  obtain ⟨W,ad,price⟩ := b.realize
  exact ⟨AlgebraicClosure ℚ,inferInstance,inferInstance,H,i,J,hf,hJ,
    _,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,ad,(lt_add_one _).trans_le price⟩

end FieldTarget.AxisCollision

#print axioms FieldTarget.AxisCollision.uniform
#print axioms FieldTarget.AxisCollision.wins
