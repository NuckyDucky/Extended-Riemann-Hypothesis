import AxisBarrier
import AxisControl
import AxisPriceCold
import AxisPricePatch
import AxisReflection
import AxisSparse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import OrbitContext
import OrbitJob


/-!
# Isolating the mirror and crossing inputs in the packed build

A conditional proof assembled from the signed and radix sources at
fa9f9873926ef1757d247191e65688f76dbc4ab7. Lean is asked for two explicit
inputs. No proof of either input is imported to discharge it here.
Upstream adaptations use OpenAI math, Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


/-
The lower estimate assembly below follows OpenAI math, Apache-2.0,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean.
We stop at the price laws before invoking a height theorem or a cube amplifier.
-/

namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

/-- Lower transaction, geometric and transference estimates. -/
theorem laws (noCrossing : NoCrossing) : TensorPrice.Laws := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  exact @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.laws

/-
The planar minimizer and finite-device input are from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0),
Schanuel/Cube/{Plane,Amplification}.lean. AxisPriceLaws records
the lower geometric and transference estimates separately.
-/

/-!
# Local supply on the price axis

The geometric argument is over the given field. The only archimedean
obstruction used below is the fixed-radius statement derived from pairs.
The complex lift is arbitrary and serves only to evaluate a profile.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Schanuel.Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis (ColdPrice)
open private Challenge.wins from OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification

variable {K : Type} [Field K] [NumberField K]

theorem of_pairs [Laws] (e : K →+* ℂ) {p : Price K Plane} (metric : p.d = dist)
    (hom : Homog p) (pairs : Pairs p) :
    ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  obtain ⟨C, h, tp⟩ := convert metric hom e
  exact ⟨C, radius metric hom pairs h, tp⟩

/-- Applies to every number field equipped with a complex embedding. -/
theorem field_price (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) (e : K →+* ℂ) : ∃ C : ColdPrice K, Radius C ∧ IntegerTP C := by
  let : Laws := laws nc
  let := Geodesic.geometry e
  obtain ⟨p, hp⟩ := base (K := K)
  exact of_pairs e hp.dist hp.homog (pairs_of_square (reduction Challenge.wins hp))

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.of_pairs
#print axioms FieldTarget.AxisPrice.field_price

/-
The envelope sampler and the finite-to-global descent are from OpenAI
math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
See Price/Envelope/Wire.lean and Price/Descent.lean.
-/

/-!
# Price supply through the finite inequality

The field branch runs through the lower transaction laws, two tagged
tests, the uniform radius, the recursive cutoff, and the integer relay.
The final descent is the existing compactness argument.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- An identity sample on any embedded number field. -/
theorem at_identity (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) (K : Subfield ℂ) [NumberField K] :
    ∃ C : ColdPrice K, C.ProductFormulaAt (RingHom.id K) := by
  obtain ⟨C, rad, tp⟩ := field_price nc K.subtype
  exact ⟨C, thermalize C (height rad) tp⟩

theorem local_product (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) : Price.LocalProductFormula := by
  intro K _ _
  exact at_identity nc K

theorem at_embedding (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A]
    [Algebra.IsAlgebraic ℚ A] (i : K →+* A) :
    ∃ C : ColdPrice A, C.ProductFormulaAt i := by
  obtain ⟨C, h⟩ := Price.LocalProductFormula.global (A := A) (local_product nc)
  exact ⟨C, h i⟩

end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.at_identity
#print axioms FieldTarget.AxisPrice.local_product
#print axioms FieldTarget.AxisPrice.at_embedding

/-!
# The pulse and clock stages with the same signed scalar gates

Composition through the pulse interfaces adapted from OpenAI math,
Resonance/Pulse, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. All fan instances here use the project's arithmetic split.
-/
namespace FieldTarget.AxisResonance
open NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Resonance Reflection.Mirror Primes

theorem pulse (mirrorBound : MirrorBound) : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed AxisReflection.splitting⟩

theorem digit (mb : OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound) {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  have reads : FiniteRead := finiteRead
  exact OrbitJob.digit AxisReflection.splitting (pulse mb) Q hq sa H J

end FieldTarget.AxisResonance

#print axioms FieldTarget.AxisResonance.pulse
#print axioms FieldTarget.AxisResonance.digit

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
theorem wins (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) (mb : OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound) : Adaptive := by
  intro L _ _ _
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨Q,hq⟩ := hasDigitPrimes L 1000000
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨H,hf⟩ := AxisPrice.at_embedding nc i
  obtain ⟨J,hJ⟩ := reduction hf Q.res
  refine ⟨Q,fun P => ?_⟩
  obtain ⟨C,blocks⟩ := OrbitContext.from_circuits
    (AxisResonance.digit mb Q hq.le P (H.restrict i) J)
  refine ⟨C,?_⟩
  filter_upwards [blocks (ceiling L P + 1)] with s hs
  obtain ⟨f,E,_,_,ι,_,n,_,V,a,y,w,b⟩ := hs
  obtain ⟨W,ad,price⟩ := b.realize
  exact ⟨AlgebraicClosure ℚ,inferInstance,inferInstance,H,i,J,hf,hJ,
    _,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,ad,(lt_add_one _).trans_le price⟩

end FieldTarget.AxisCollision

#print axioms FieldTarget.AxisCollision.uniform
#print axioms FieldTarget.AxisCollision.wins

/-!
# Sparse reciprocal tests for covering cores

The scale and admissibility definitions are from OpenAI math,
Primes/Scale and Comparison/{Gain,TagTest}, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisBudget

open Real Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes OrbitPrices AxisCollision

variable {K : Type} [Field K] [NumberField K]

private theorem cheaper (K : Type) [Field K] [NumberField K] {P P' : ScaleParams}
    (hc : P.c ≤ P'.c) : ceiling K P' ≤ ceiling K P := by
  have pos : 0 < min 1 P.c := lt_min zero_lt_one P.c_pos
  have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have nonneg : 0 ≤ 1 + (Module.finrank ℚ K : ℝ) * (1 + log 3) := by positivity
  unfold ceiling
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (by norm_num) pos
      (min_le_min le_rfl hc)) le_rfl) nonneg)

/-- The same arrays work at a smaller core, larger c and larger budget.
The two dilation bands may be unrelated. -/
theorem transport {Q : DigitPrime K} {P P' : ScaleParams}
    {s : Scale Q.q P} {t : Scale Q.q P'} {C C' : ℕ}
    (hb : s.b = t.b) (hm : s.m = t.m) (hc : P.c ≤ P'.c)
    (hcore : t.core.carrier ⊆ s.core.carrier) (hC : C ≤ C')
    (hit : Hit Q C s) : Hit Q C' t := by
  have one : (1:ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  rcases s with ⟨b,m,u,bg,me,mp,L,R,D,rL,rD⟩
  rcases t with ⟨b',m',u',bg',me',mp',L',R',D',rL',rD'⟩
  change b = b' at hb
  change m = m' at hm
  cases hb
  cases hm
  obtain ⟨A,_,_,H,i,J,hf,hJ,E,_,_,ι,_,n,_,V,lows,y,adm,above⟩ := hit
  refine ⟨A,inferInstance,inferInstance,H,i,J,hf,hJ,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,lows,y,?_,(cheaper K hc).trans_lt above⟩
  refine ⟨adm.low.mono le_rfl (pow_le_pow_right₀ one hC), ?_, ?_⟩
  · intro j x
    exact (adm.height j x).mono (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (sqrt_nonneg _)))
  · intro k _ B test good j p hp
    exact adm.tag (k := k) (A := B) ⟨test.toCoreTest, test.q_ne, test.l, hcore test.mem⟩
      ⟨good.available, good.low⟩ j p hp

/-- Denominators are positive even at d = 0. -/
noncomputable def sample (J : ℕ) (hj : 100000 ≤ J) (d : ℕ) : ScaleParams :=
  ⟨J, hj, 1 / ((d:ℝ) + 1), by positivity⟩

/-- For each exponent the denominators can be arbitrarily sparse.
The winning powers can in turn depend on the denominator. Each realizable
core carrier requires just one covering witness, on a dilation band of
the witness's choice. Its budget may be any integer up to the common C. -/
def Tests (Q : DigitPrime K) : Prop :=
  ∀ (J : ℕ) (hj : 100000 ≤ J), ∃ᶠ d : ℕ in atTop,
    ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ U : Set ℝ,
      (∃ t : Scale Q.q (sample J hj d), t.b = Q.q ^ k ∧ t.core.carrier = U) →
      ∃ s : Scale Q.q (sample J hj d), s.b = Q.q ^ k ∧ U ⊆ s.core.carrier ∧
        ∃ D : ℕ, D ≤ C ∧ Hit Q D s

private theorem weaken {q : ℕ} {P P' : ScaleParams} (t : Scale q P')
    (hc : P.c ≤ P'.c) : RegularH t.b t.m P.c t.H := by
  have hn := log_nonneg (show (1:ℝ) ≤ t.m by exact_mod_cast t.m_pos)
  exact ⟨t.regH.subset, (mul_le_mul_of_nonneg_right hc hn).trans t.regH.le_card,
    t.regH.card_le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ P.c_pos hc) hn),
    fun i hi => hc.trans (t.regH.length i hi)⟩

theorem promote (Q : DigitPrime K) (h : Tests Q) (P : ScaleParams) :
    ∃ C : ℕ, ∃ᶠ k : ℕ in atTop, ∀ s : Scale Q.q P, s.b = Q.q ^ k → Hit Q C s := by
  have small : ∀ᶠ d : ℕ in atTop, (sample P.J P.J_large d).c ≤ P.c :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds P.c_pos)
  obtain ⟨d,⟨C,wins⟩,hc⟩ := ((h P.J P.J_large).and_eventually small).exists
  refine ⟨C,wins.mono ?_⟩
  intro k win t ht
  let r : Scale Q.q (sample P.J P.J_large d) :=
    ⟨t.b,t.m,t.u,t.b_ge,t.m_eq,t.m_pow,t.L,t.core,t.H,t.regL,weaken (P := sample P.J P.J_large d) t hc⟩
  obtain ⟨s,hs,hsub,D,hD,hit⟩ := win t.core.carrier ⟨r,ht,rfl⟩
  have hb := hs.trans ht.symm
  have hm : s.m = t.m :=
    s.m_eq.trans ((congrArg (fun b : ℕ => b ^ P.J) hb).trans t.m_eq.symm)
  exact transport hb hm hc hsub hD hit

theorem of_full (Q : DigitPrime K)
    (h : ∀ P : ScaleParams, ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P, Hit Q C s) :
    Tests Q := by
  intro J hj
  apply Eventually.frequently
  apply Eventually.of_forall
  intro d
  obtain ⟨C, large⟩ := h (sample J hj d)
  rw [Scale.large, eventually_comap] at large
  have all : ∀ᶠ k : ℕ in atTop, ∀ s : Scale Q.q (sample J hj d),
      s.b = Q.q ^ k → Hit Q C s :=
    (tendsto_pow_atTop_atTop_of_one_lt Q.prime_q.one_lt).eventually large
  refine ⟨C, all.frequently.mono ?_⟩
  rintro k hk U ⟨s,hs,rfl⟩
  exact ⟨s,hs,Set.Subset.rfl,C,le_rfl,hk s hs⟩

end FieldTarget.AxisBudget

#print axioms FieldTarget.AxisBudget.transport
#print axioms FieldTarget.AxisBudget.sample
#print axioms FieldTarget.AxisBudget.Tests
#print axioms FieldTarget.AxisBudget.promote
#print axioms FieldTarget.AxisBudget.of_full

/-!
# Control along cofinal powers

The winning sequence may depend on the scale parameters. Every regular scale
above a winning base may have its own choice of embedding, prices and array.
Recovery on a fixed core uses a separate sequence of successful tests.
The proof adapts AxisInterior, AxisControl and AxisCollision. The Scale and
schedule interfaces are from OpenAI math, Primes/Scale, Activation/High/Schedule,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisCofinal
open Filter Real Topology NumberField
open AxisBarrier AxisGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open scoped Classical
open private tolerance from AxisInterior

variable {q : ℕ} {P : ScaleParams}

/-- An eventual fact on scales holds on every fibre of every late power. -/
theorem fibres (hq : 1 < q) {R : Scale q P → Prop}
    (h : ∀ᶠ s in Scale.large q P, R s) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → R s := by
  rw [Scale.large,eventually_comap] at h
  exact (tendsto_pow_atTop_atTop_of_one_lt hq).eventually h

/-- The same fundamental band admits a suitable thickening at every late
power, so even an arbitrarily sparse sequence of successful tests suffices. -/
theorem revisit (hq : 1 < q) (s : Scale q P) :
    ∃ P' : ScaleParams, ∀ᶠ k : ℕ in atTop,
      ∃ t : Scale q P', t.b = q^k ∧ ∀ (x y : ℝ),
        0 < x → 0 < y → |log y - log x| ≤ (radius P').outer →
        s.core.primes x ⊆ t.core.primes y := by
  obtain ⟨r,hr,ht⟩ := tolerance s
  let c := min r (1/1000)
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ 1/1000 := min_le_right ..
  let P' : ScaleParams := ⟨100000,by decide,c,hc⟩
  have hp : c^2*(100000:ℝ) < 2 := by nlinarith only [hc,hu]
  have hs : (radius P').outer < r :=
    (min_le_right (1/4:ℝ) (c/4)).trans_lt (by linarith only [hr,show c ≤ r from min_le_left ..])
  have hJ : 0 < P'.J := (by decide : 0 < (100000:ℕ))
  have hh := OrbitCapacity.eventual P'.c_pos (show c < 1 by linarith only [hu])
    (by simpa only [P',Nat.cast_ofNat] using hp : P'.c^2 * (P'.J:ℝ) < 2) hJ
  have hrestore := (tendsto_pow_atTop hJ.ne').eventually (AxisInterior.restore s)
  refine ⟨P',?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    ((eventually_ge_atTop s.b).and (hh.and hrestore))] with k h
  obtain ⟨hb,⟨H,hH⟩,hcore⟩ := h
  obtain ⟨C,hC,hkeep⟩ := hcore _ hb
  let t : Scale q P' := ⟨q^k,(q^k)^P'.J,k*P'.J,s.b_ge.trans hb,rfl,
    (pow_mul ..).symm,s.L,C,H,hC,hH⟩
  refine ⟨t,rfl,fun x y hx hy hxy p hm => ?_⟩
  exact C.mem_primes.mpr (hkeep _ (s.core.mem_primes.mp hm) _
    (ht x y hx hy (hxy.trans_lt hs) p hm))

/-- Every scale on a winning fibre is locked in every direction. -/
def Locks (K : Type) [Field K] [NumberField K] (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∃ C A : ℝ, ∃ᶠ k : ℕ in atTop,
    ∀ s : Scale q P, s.b = q ^ k → ∀ g : Gal(K/ℚ),
      Locked s (primeWeight g) (primeWeight (1 : Gal(K/ℚ)))
        (Module.finrank ℚ K) C A

section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem upper (hq : 1 < q) (h : Locks K q) (s : Scale q P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ g : Gal(K/ℚ),
      s.core.weight x (primeWeight g) < log q / Module.finrank ℚ K + ε := by
  obtain ⟨P',again⟩ := revisit hq s
  obtain ⟨C,A,hl⟩ := h P'
  have stop := fibres (P := P') hq
    (prevent C A (show 0 < Module.finrank ℚ K from Module.finrank_pos) hε)
  obtain ⟨k,lock,⟨t,ht,hsub⟩,avoid⟩ := (hl.and_eventually (again.and stop)).exists
  refine eventually_all.mpr fun g => ?_
  have no := avoid t ht (lock t ht g) (primeWeight_nonneg g) (AxisControl.split K)
  rw [Repeated,not_frequently] at no
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually no] with x hx hno
  by_contra! he
  apply hno
  intro y hy
  obtain ⟨hy',hxy⟩ := Batch.mem_window.mp hy
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub x y hx hy' hxy)
    fun p _ _ => primeWeight_nonneg g p)

/-- On any fixed regular scale the core pays all but one unit of the
height baseline for every direction simultaneously. -/
theorem lower (hq : 1 < q) (h : Locks K q) (s : Scale q P) (g : Gal(K/ℚ)) :
    Base s (Module.finrank ℚ K) (primeWeight g) := by
  let d := Module.finrank ℚ K
  let δ := 1 / (s.m:ℝ)^3
  let ε := (1 / (s.m:ℝ) - δ) / d
  have hd : 0 < d := Module.finrank_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hε : 0 < ε := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (one_pos.trans hm) (lt_self_pow₀ hm (by decide)))) hd'
  have hc : Fintype.card Gal(K/ℚ) = d := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have mass := AxisLayer.band K s.core
    (show log q - δ - ε < s.core.logLength from
      (sub_lt_self _ hε).trans_le s.regL.core_length)
  unfold Base
  filter_upwards [upper hq h s hε,mass] with x hx ht
  have hv : (d:ℝ) * ε ≤ 1 / (s.m:ℝ) - δ := (mul_div_cancel₀ _ hd'.ne').le
  exact AxisControl.recover hc hd hv ht (fun i => (hx i).le) g

theorem raw (hq : 1 < q) (h : Locks K q) (P : ScaleParams) :
    ∃ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,A,hl⟩ := h P
  have stop := fibres (P := P) hq
    (prevent_regular C A (show 0 < Module.finrank ℚ K from Module.finrank_pos))
  exact (hl.and_eventually stop).mono fun _ h' s hs g =>
    h'.2 s hs (h'.1 s hs g⁻¹) (lower hq h s g⁻¹) (AxisControl.split K)

end

attribute [local instance] readKnowledge

theorem control {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (Q : DigitPrime K)
    (wins : ∀ P : ScaleParams, ∃ C : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ s : Scale Q.q P, s.b = Q.q ^ k → FieldTarget.AxisCollision.Hit Q C s)
    (P : ScaleParams) :
    ∃ᶠ k : ℕ in atTop, ∀ s : Scale Q.q P, s.b = Q.q ^ k → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  refine raw Q.prime_q.one_lt (fun P' => ?_) P
  obtain ⟨C,h⟩ := wins P'
  obtain ⟨B,large⟩ := AxisCollision.uniform Transfer.transfer (AxisLayer.auxPrime K) Q P' C
  refine ⟨C,B,(h.and_eventually (fibres Q.prime_q.one_lt large)).mono ?_⟩
  intro k hk s hs g
  obtain ⟨A,_,_,H,i,J,hf,hJ,E,_,_,ι,_,n,_,V,lows,y,adm,above⟩ := hk.1 s hs
  exact hk.2 s hs H i hf J hJ g adm above

end FieldTarget.AxisCofinal

#print axioms FieldTarget.AxisCofinal.fibres
#print axioms FieldTarget.AxisCofinal.revisit
#print axioms FieldTarget.AxisCofinal.upper
#print axioms FieldTarget.AxisCofinal.lower
#print axioms FieldTarget.AxisCofinal.raw
#print axioms FieldTarget.AxisCofinal.control

/-!
# The sparse price criterion and its exact obstruction

There are three independent choices. A label determines an exponent,
an arbitrarily small reciprocal fixes a band parameter, and a cofinal
family of powers supplies the common bases. Every scale may use its own
compatible prices. The existing construction discharges this criterion.
-/
namespace FieldTarget.AxisSigned
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes AxisBudget AxisCollision PrimePairs

/-- A field needs one digit prime and sparse tests. -/
def Criterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ Q : DigitPrime K, Tests Q

theorem sufficient (works : Criterion) : _root_.ExtendedRiemannHypothesis.Statement := by
  apply AxisSparse.conclusion AxisSparse.signal
  intro K _ _ _
  obtain ⟨Q,h⟩ := works K
  exact ⟨Q.q,Q.prime_q,AxisCofinal.control Q (promote Q h)⟩

variable {K : Type} [Field K] [NumberField K]

/-- One exponent defeats all sufficiently large denominators. For every
budget and every sufficiently late power, there is a realizable core such
that every covering scale fails for every allowed smaller budget. -/
def Losing (Q : DigitPrime K) : Prop :=
  ∃ (J : ℕ) (hj : 100000 ≤ J), ∀ᶠ d : ℕ in atTop, ∀ C : ℕ,
    ∀ᶠ k : ℕ in atTop, ∃ t : Scale Q.q (AxisBudget.sample J hj d),
      t.b = Q.q ^ k ∧ ∀ s : Scale Q.q (AxisBudget.sample J hj d),
        s.b = Q.q ^ k → t.core.carrier ⊆ s.core.carrier →
        ∀ D : ℕ, D ≤ C → ¬ Hit Q D s

theorem losing_iff (Q : DigitPrime K) : Losing Q ↔ ¬ Tests Q := by
  constructor
  · rintro ⟨J,hj,allD⟩ h
    obtain ⟨d,⟨C,works⟩,fail⟩ := ((h J hj).and_eventually allD).exists
    obtain ⟨k,good,t,ht,none⟩ := (works.and_eventually (fail C)).exists
    obtain ⟨s,hs,sub,D,hD,hit⟩ := good t.core.carrier ⟨t,ht,rfl⟩
    exact none s hs sub D hD hit
  · intro h
    obtain ⟨J,h⟩ := not_forall.mp h
    obtain ⟨hj,h⟩ := not_forall.mp h
    rw [not_frequently] at h
    refine ⟨J,hj,h.mono ?_⟩
    intro d hd C
    have late := not_exists.mp hd C
    rw [not_frequently] at late
    filter_upwards [late] with k hk
    obtain ⟨U,fail⟩ := not_forall.mp hk
    obtain ⟨⟨t,ht,he⟩,none⟩ := not_imp.mp fail
    subst U
    exact ⟨t,ht,fun s hs sub D hD hit => none ⟨s,hs,sub,D,hD,hit⟩⟩

theorem field_of_failure (bad : ¬ _root_.ExtendedRiemannHypothesis.Statement) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      ∀ Q : DigitPrime K, Losing Q := by
  by_contra h
  apply bad
  apply sufficient
  intro L _ _ _
  by_contra miss
  exact h ⟨L,inferInstance,inferInstance,inferInstance,fun Q =>
    (losing_iff Q).mpr (not_exists.mp miss Q)⟩

theorem provided (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) (mb : OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound) : Criterion := by
  intro L _ _ _
  obtain ⟨Q,h⟩ := AxisCollision.wins nc mb L
  exact ⟨Q,of_full Q h⟩

/-- Evaluate both inequalities on the same field, prime, reciprocal,
power, core, width and successful witness. -/
theorem of_mirror_noCrossing (nc : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing) (mb : OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound) : _root_.ExtendedRiemannHypothesis.Statement := by
  by_contra h
  obtain ⟨L,_,_,_,fail⟩ := field_of_failure h
  obtain ⟨Q,w⟩ := provided nc mb L
  exact (losing_iff Q).mp (fail Q) w

end FieldTarget.AxisSigned

#print axioms FieldTarget.AxisSigned.sufficient
#print axioms FieldTarget.AxisSigned.losing_iff
#print axioms FieldTarget.AxisSigned.field_of_failure
#print axioms FieldTarget.AxisSigned.provided
#check FieldTarget.AxisSigned.of_mirror_noCrossing
#print axioms FieldTarget.AxisSigned.of_mirror_noCrossing
