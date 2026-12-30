import StripPlan
import RateAnalytic

/-! ## Separate installation and extension margins

Based on the local RateSupply. The installation uses the real area W
and margin τ while the subsequent extensions use the independent R.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows OrbArithmetic.Points
open PrimeOrb.Strips
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open MeasureTheory

open OAI.NumberTheory.Transcendence.Arith
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}


variable {E : ℝ}
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ} {r : Radius}

theorem supply {W R p F : ℝ} (hw : 0 < W) (mode : Plan d R p) (hr : 1 ≤ R)
    (hf : p < F) (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Tube r.outer s g V S (z l)) 
    (heq : C*√(log s.m) = E)
    (space : height s d C + R < s.m*(s.core.logLength/d) + W/d)
    (high : ENNReal.ofReal W ≤ volume (spike s d (primeWeight g)
      (E+reserve (W/(r.inner/2)) τ)))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + exp (-τ) + F)*n := by
  have ri := half_pos r.inner_pos
  have hN := div_pos hw ri
  obtain ⟨Z,B,hZ,hz,len,near⟩ := Tiles.select ri hw high
  have hot : ∀ v ∈ Z, HighPoint s d (primeWeight g) (E+reserve (W/(r.inner/2)) τ) v := hz
  have cover : CoversCells r Z B := near
  let installed := install (shape r) z S [blockOf Z]
  have back := cover.backs S z
  have below := cover.below (s := s) (fun v hv => (hot v hv).1)
  have room : height s d C + R < s.m*(s.core.logLength/d) + B.logLength/d :=
    space.trans_le (add_le_add le_rfl (div_le_div_of_nonneg_right len (Nat.cast_nonneg _)))
  have keeps : Preserves S installed := fun _ _ => install_has_old _ _ _
  obtain ⟨U,D,j,hk,hb,hl,hc⟩ := mode.extend heat hPF hd hr hf ha den hh width
    (fun l => tube_eligible r.outer_pos (eligible l)) keeps back below room target
  refine ⟨U,D,j,hk,hb,hl,?_⟩
  have seed := center_cost heat hPF hh width ch eligible hot hZ hN.le hτ heq
  change installed.bar V (H.global i) ≤ _ at seed
  linarith only [seed,hc]

#print axioms supply
end OrbArithmetic.Rungs
