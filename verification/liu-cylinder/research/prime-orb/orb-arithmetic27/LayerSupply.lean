import LayerPrice
import LayerPartition

/-! ## From actual high-band inequalities to arbitrary readout length -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

open OAI.NumberTheory.Transcendence.Arith
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
open AxisGrowth (Base)

variable {E : ℝ}
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Mask.Law]
  {g : Gal(K/ℚ)} {C : ℝ} {r : Radius}

theorem supply (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l))
    (heq : C*√(log s.m) = E)
    {D : ℕ} (hD : 2 ≤ D) (sup : Supports P.c d (primeWeight (1 : Gal(K/ℚ))) D)
    (len : required d E τ + 1 ≤ s.H.logLength)
    (high : ∀ u ∈ s.H.carrier, log q/d + (E+(toll P.c d D+τ))/s.m ≤
      s.core.weight (u/s.X) (primeWeight g))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + 3/2*exp (-τ))*n := by
  have hot (u : ℝ) (hu : u ∈ s.H.carrier) :
      HighPoint s d (primeWeight g) (E+(toll P.c d D+τ)) (log (u/s.X)) := by
    unfold HighPoint
    rw [exp_log (div_pos (s.H.pos_of_mem hu) s.X_pos)]
    exact ⟨div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le,high u hu⟩
  obtain ⟨N,R,runs,sz⟩ := translated s hot
  let B := R.band Finset.univ
  have room : C * √(log s.m) + (ask d 0 τ/2+1) + 2 ≤ B.logLength / d := by
    rw [heq,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
    exact (show required d E τ ≤ (∑ i, R.width i) - 1 by rw [sz];linarith only [len]).trans R.length
  have keeps : Preserves S (S ++ R.panel z) := fun _ _ h => h.inl _
  obtain ⟨U,A',j,hk,hb,hl,hc⟩ := extend_strong heat hPF hd hτ ha den hh width
    eligible keeps (R.backs S z) (fun _ hx => R.deep runs (I := Finset.univ) hx) room target
  refine ⟨U,A',j,hk,hb,hl,?_⟩
  have cost := R.cost heat hPF hd hD hτ sup runs hh width ch eligible heq
  linarith only [cost,hc]

#print axioms supply
end OrbArithmetic.Layers
