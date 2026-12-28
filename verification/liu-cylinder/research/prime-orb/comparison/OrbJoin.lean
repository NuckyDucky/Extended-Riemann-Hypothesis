import OrbCompareGain
import OrbEndpoint
import OrbFourSupply

/-!
# Reconnect the original interfaces and mark both price inputs

ArithmeticTarget retains the body of ArithmeticBound from OpenAI math,
ExtendedRiemannHypothesis/Activation/Statement.lean at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
We use a local name to avoid a collision if the original is imported.
The comparison proofs do not appeal to the original bound.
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

def ArithmeticTarget : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

/-- Every positive constant works as the cap for one common pair.
The caller supplies the pair. No extra distributional premise is required. -/
theorem any_cap [IsGalois ℚ K] (Q : DigitPrime K)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hp : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q)) (hr : IsReduction (H.global i) Q.res J)
    (P : ScaleParams) (C : ℕ) {B : ℝ} (hb : 0 < B) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain (H.restrict i) J V lows y < B := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc := P.c_pos
  have pos : 0 < P.c^2/Module.finrank ℚ K := by positivity
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  have small := (tendsto_rpow_neg_atTop (half_pos pos)).comp m
  filter_upwards [upper Q P C (half_pos pos) (half_lt_self pos),
    small.eventually (gt_mem_nhds hb)] with s u h
  intro g he E _ _ ι _ n _ V a y adm
  exact (u g he H i hp J hr adm).trans_lt h

theorem restore (supply : type_of% (@_root_.OrbArithmetic.price_pair)) : ArithmeticTarget := by
  intro K _ _ _ _ Q
  obtain ⟨H,i,J,hp,hr⟩ := supply Q
  refine ⟨H.restrict i,J,fun sa g C => ⟨1,?_⟩⟩
  filter_upwards [any_cap Q H i hp J hr sa C one_pos] with s u
  intro he E _ _ ι _ n _ V a y adm
  exact (u g he adm).le
end PrimeOrb.Compare

namespace PrimeOrb.Four
open FieldTarget FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

theorem arithmetic (w : Witness) : PrimeOrb.Compare.ArithmeticTarget :=
  PrimeOrb.Compare.restore (pair w)

theorem statement (w : Witness) : _root_.ExtendedRiemannHypothesis.Statement :=
  PrimeOrb.Compare.from_pair (pair w)

theorem of_order_failure (h : Failure) : _root_.ExtendedRiemannHypothesis.Statement :=
  statement (of_failure h)

theorem of_span_failure (h : ¬ AsymptoticSpan (cross 1).obj stock) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  of_order_failure (fun order => h (order.buy rfl))

/-- Mark the historical supplier in a separate declaration. -/
theorem supported_failure : Failure :=
  fun order => RootedPrice.cannot_buy OrbMatrixInput.matrix_obstruction (order.buy rfl)

theorem supported_square : Square := failure_iff_square.mp supported_failure

theorem supported : _root_.ExtendedRiemannHypothesis.Statement :=
  of_order_failure supported_failure

end PrimeOrb.Four
end

#print axioms PrimeOrb.Compare.any_cap
#print axioms PrimeOrb.Compare.restore
#print axioms PrimeOrb.Four.arithmetic
#print axioms PrimeOrb.Four.statement
#print axioms PrimeOrb.Four.of_order_failure
#print axioms PrimeOrb.Four.of_span_failure
#print axioms PrimeOrb.Four.supported_failure
#print axioms PrimeOrb.Four.supported_square
#print axioms PrimeOrb.Four.supported
