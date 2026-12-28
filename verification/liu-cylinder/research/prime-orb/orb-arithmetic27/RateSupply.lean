import RateBack
import RateStrip
import ArcMass

/-! ## Exact area is sufficient to pay for the entire installation -/
noncomputable section
namespace OrbArithmetic.Points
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

def required (d : ℕ) (E τ : ℝ) := (E + (ask d 0 τ/2+1) + 2) * d

lemma required_eq (d : ℕ) (E τ : ℝ) :
    required d E τ = (E+4*d+13+τ)*d := by unfold required ask;push_cast;ring

lemma required_pos {d : ℕ} {E τ : ℝ} (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    0 < required d E τ := by rw [required_eq];positivity

def tiles (r : Radius) (d : ℕ) (E τ : ℝ) := required d E τ / (r.inner/2)

open OAI.NumberTheory.Transcendence.Arith
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
open AxisGrowth (Base)

variable {E : ℝ}
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ} {r : Radius}

theorem area_supply (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global i) (n * budget s))
    (eligible : ∀ l, Tube r.outer s g V S (z l)) (he : 0 ≤ E)
    (heq : C*√(log s.m) = E)
    (high : ENNReal.ofReal (required d E τ) ≤ volume (spike s d (primeWeight g)
      (E+reserve (tiles r d E τ) τ)))
    (target : ℝ) :
    ∃ (U : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S U ∧ Backs U z D j ∧
      target < D.logLength / d ∧
      U.bar V (H.global i) ≤ S.bar V (H.global i) +
        (1 / (s.b:ℝ)^39 + 3/2*exp (-τ))*n := by
  have k := required_pos hd he hτ
  have ri := half_pos r.inner_pos
  have hN := div_pos k ri
  obtain ⟨Z,B,hZ,hz,len,near⟩ := Tiles.select ri k high
  have hot : ∀ v ∈ Z, HighPoint s d (primeWeight g) (E+reserve (tiles r d E τ) τ) v := hz
  have cover : CoversCells r Z B := near
  let F := install (shape r) z S [blockOf Z]
  have back := cover.backs S z
  have below := cover.below (s := s) (fun v hv => (hot v hv).1)
  have room : C * √(log s.m) + (ask d 0 τ/2+1) + 2 ≤ B.logLength / d := by
    rw [heq,le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
    exact len
  have keeps : Preserves S F := fun _ _ => install_has_old _ _ _
  obtain ⟨U,D,j,hk,hb,hl,hc⟩ := extend_strong heat hPF hd hτ ha den hh width
    (fun l => tube_eligible r.outer_pos (eligible l)) keeps back below room target
  refine ⟨U,D,j,hk,hb,hl,?_⟩
  have seed := center_cost heat hPF hh width ch eligible hot hZ hN.le hτ heq
  change F.bar V (H.global i) ≤ _ at seed
  linarith only [seed,hc]

#print axioms required_eq
#print axioms required_pos
#print axioms area_supply
end OrbArithmetic.Points
