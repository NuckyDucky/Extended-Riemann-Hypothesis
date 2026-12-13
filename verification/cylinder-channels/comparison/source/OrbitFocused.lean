import OrbitGuard
import OrbitIntegerPrice
import OrbitReciprocity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight

/-!
# Two restricted inputs to the determinant comparison

Only the forward character match and the integer relay bound enter
the calculation below. The actual price still comes from OpenAI's
height obstruction. The proof does not assert that either arithmetic
input can be eliminated.

Based on the price and circuit interfaces of OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitFocused
open NumberField Filter PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith
open Activation Primes OrbitIntegerPrice
open private reduction from CylinderCeiling

/-- The same cold price witnesses both requirements. -/
theorem input : LocalInput := by
  intro F _ hi
  obtain ⟨H,hA,hT⟩ := Price.Height.exists_of_heightObstruction Price.Height.heightObstruction F hi
  exact ⟨H,hA,(restrict_iff H (algebraMap ℚ F)).mpr (of_upper hT)⟩

attribute [local instance] readKnowledge

/-- The comparison at one embedding requires a single product formula.
The analytic proof needs the forward direction of reciprocity. -/
theorem from_inputs (hp : LocalInput) [CFT.Reciprocity]
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams, OrbitCap.Raw K q P := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨H,hf⟩ := at_embedding hp i
  obtain ⟨J,hJ⟩ := reduction hf Q.res
  have cheb := OrbitFrob.chebotarev K (OrbitReciprocity.of_reciprocity K)
  have bound := OrbitPrices.bounded Transfer.transfer cheb Q H i hf J hJ
  refine ⟨Q.q,Q.prime_q,fun P => (OrbitCap.raw_iff K Q.q P).mpr ?_⟩
  obtain ⟨C,blocks⟩ := OrbitGuard.crosses (OrbitContext.from_circuits
    (OrbitJob.digit Fan.splitting Resonance.pulse Q hq.le P (H.restrict i) J))
  filter_upwards [blocks,bound P C] with s hs cap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,R,hr,b⟩ := hs
  obtain ⟨_,ad,price⟩ := b.realize
  intro g hg
  exact hr.not_ge (price.trans (cap g hg ad))

theorem raw (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ P, OrbitCap.Raw K q P := by
  have := OrbitReciprocity.reciprocity
  exact from_inputs input K

theorem matrices (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ {k : Type} [Field k] (i : k →+* K), RelativeGrid.ExactCap i q := by
  obtain ⟨q,hq,h⟩ := raw K
  exact ⟨q,hq,fun {_} _ i => OrbitGuard.matrix h i⟩

open PrimeHorn MinimalCompositum ArtinPrimitiveRootsConjecture SuperZeta.Moments Topology
open CylinderBand CylinderBand.Twelve TurnReading RelativeSelector

theorem cylinder : ∃ q : ℕ, q.Prime ∧ CylinderERH.Bound q := by
  obtain ⟨q,hq,h⟩ := matrices Upper
  have hc := (RelativeGrid.exactCap_iff lowerInclusion q).mp (h lowerInclusion)
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨N,hv⟩ := (SpireReader.uniform SpireReader.neutral_exists hw
    (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨q,hq,CylinderERH.of_observed hv P ((SpireReader.cap_exact hv P q).mpr hc)⟩

end FieldTarget.OrbitFocused

#print axioms FieldTarget.OrbitFocused.input
#print axioms FieldTarget.OrbitFocused.from_inputs
#print axioms FieldTarget.OrbitFocused.raw
#print axioms FieldTarget.OrbitFocused.matrices
#print axioms FieldTarget.OrbitFocused.cylinder
