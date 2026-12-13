import OrbitJob
import OrbitContext
import OrbitSpire
import OrbitPrices
import OrbitCap

/-!
# A single numerical threshold for the cylinder comparison

For each scale parameter and each actual pair of prices, a terminal
block is needed at just one specified margin. The width parameter and
the number of lanes can be chosen after this margin. One fixed digit
prime works simultaneously for every embedded subfield.
-/
namespace FieldTarget.OrbitGuard
open Real Filter NumberField PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes OrbitContext

variable {K : Type} [Field K] [NumberField K]

/-- A single target. The normalized margin can approach the ceiling
as closely as desired and may vary from one scale to the next. -/
def Crosses (Q : DigitPrime K) (P : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q P,
    ∃ (f : Fin 3 → Finset Plane) (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (a : ι → Low Q E) (y w : Fin n → E → 𝓞 K) (R : ℝ),
      OrbitPrices.ceiling K P < R ∧ Block Q s H J C R f V a y w

theorem crosses {Q : DigitPrime K} {P : ScaleParams}
    {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} (h : Supply Q P H J) :
    Crosses Q P H J := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [h (OrbitPrices.ceiling K P + 1)] with s hs
  obtain ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,b⟩ := hs
  exact ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,_,lt_add_one _,b⟩

variable [IsGalois ℚ K]

/-- This is the sufficiency direction. The price pair is chosen first,
before any of the scale data or width parameters are supplied. -/
theorem sufficient (Q : DigitPrime K) :
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)), ∀ P : ScaleParams,
      Crosses Q P H J → OrbitCap.Raw K Q.q P := by
  obtain ⟨H,J,h⟩ := OrbitPrices.prices K
    (OrbitFrob.chebotarev K (PaintedTower.analytic K)) Q
  refine ⟨H,J,fun P test => (OrbitCap.raw_iff K Q.q P).mpr ?_⟩
  obtain ⟨C,blocks⟩ := test
  filter_upwards [blocks,h P C] with s hs cap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,R,hr,b⟩ := hs
  obtain ⟨_,ad,price⟩ := b.realize
  intro g hg
  exact hr.not_ge (price.trans (cap g hg ad))

omit [IsGalois ℚ K] in
/-- A single digit prime controls the signed determinant for all field embeddings. -/
theorem matrix {q : ℕ} (h : ∀ P, OrbitCap.Raw K q P)
    {k : Type} [Field k] (i : k →+* K) : RelativeGrid.ExactCap i q :=
  (RelativeGrid.exactCap_iff i q).mpr (OrbitCap.cap_of_raw i h)

attribute [local instance] readKnowledge

/-- The single crossing is supplied by the least admissible sizing and
the three mandatory time spans in the clock. -/
theorem raw (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ P, OrbitCap.Raw K q P := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  obtain ⟨H,J,h⟩ := sufficient Q
  exact ⟨Q.q,Q.prime_q,fun P => h P (crosses (from_circuits
    (OrbitJob.digit Fan.splitting Resonance.pulse Q hq.le P H J)))⟩

theorem all_matrices (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ {k : Type} [Field k] (i : k →+* K), RelativeGrid.ExactCap i q := by
  obtain ⟨q,hq,h⟩ := raw K
  exact ⟨q,hq,fun {_} _ i => matrix h i⟩

open PrimeHorn MinimalCompositum ArtinPrimitiveRootsConjecture SuperZeta.Moments Topology
open CylinderBand CylinderBand.Twelve TurnReading RelativeSelector

/-- The same bound supplies the signed observation inequality on the
degree-twenty-four cylinder, with the moment normalization fixed at one. -/
theorem cylinder : ∃ q : ℕ, q.Prime ∧ CylinderERH.Bound q := by
  obtain ⟨q,hq,h⟩ := all_matrices Upper
  have hc := (RelativeGrid.exactCap_iff lowerInclusion q).mp (h lowerInclusion)
  obtain ⟨w,hw⟩ := observations_exist 1 one_ne_zero
  obtain ⟨N,hv⟩ := (SpireReader.uniform SpireReader.neutral_exists hw
    (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)).exists
  let P : PlaceChoices := fun _ hp => chooseSexticPlaces hp
  exact ⟨q,hq,CylinderERH.of_observed hv P ((SpireReader.cap_exact hv P q).mpr hc)⟩

end FieldTarget.OrbitGuard

#print axioms FieldTarget.OrbitGuard.crosses
#print axioms FieldTarget.OrbitGuard.sufficient
#print axioms FieldTarget.OrbitGuard.matrix
#print axioms FieldTarget.OrbitGuard.raw
#print axioms FieldTarget.OrbitGuard.all_matrices
#print axioms FieldTarget.OrbitGuard.cylinder
