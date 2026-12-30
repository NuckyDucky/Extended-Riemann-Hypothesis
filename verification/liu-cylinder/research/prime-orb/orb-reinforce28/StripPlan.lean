import StripExtend
import StripSweep

/-! ## Two prices for the same finite extension

A budget can come from a single peak estimate or from lowering
the batch. In either case the installation and final test are the same.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ}



inductive Plan (d : ℕ) (R : ℝ) : ℝ → Prop
  | single {x : ℝ} (hx : 0 < x) : Plan d R (fee d x R)
  | moving {x : ℝ} {w : ℕ} (hx : 0 < x) (hw : 0 < w) (le : w ≤ d) :
      Plan d R (Sweep.amount w x (PrimeOrb.Strips.length w x / d) R)

theorem Plan.extend {p : ℝ} (mode : Plan d R p) (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d)
    (hR : 1 ≤ R) (pay : p < U)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ h) (width : ∀ j l, WidthLE (z j l) h)
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Backs T z B 0) (below : ∀ v ∈ B.carrier, v < 1 / s.b)
    (len : h + R < s.m*(s.core.logLength/d) + B.logLength/d) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (k : ℕ), Preserves S W ∧ Backs W z D k ∧
      target < D.logLength/d ∧ W.bar V (H.global i) ≤ T.bar V (H.global i) + U*n := by
  cases mode with
  | single hx =>
    exact Rungs.extend heat hPF hd hx hR pay ha den hh width eligible keep back below len target
  | @moving x w hx hw le =>
    have hv : 0 < PrimeOrb.Strips.length w x / d := by
      unfold PrimeOrb.Strips.length
      positivity
    exact sweep hw le hv rfl heat hPF hd hx hR pay ha den hh width eligible keep back below len target

#print axioms Plan.extend
end OrbArithmetic.Rungs
