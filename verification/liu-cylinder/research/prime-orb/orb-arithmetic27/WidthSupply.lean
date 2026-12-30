import WidthPatch

/-! ## Pay only for the part of the width that has no backing -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

open AxisGrowth (Base)

def demand (d j : ℕ) (x : ℝ) := (d:ℝ)*(x+4*d+15+2*j)
def deficit (d : ℕ) (E length : ℝ) := max (E-length/d) 0

lemma demand_pos {x : ℝ} (hd : 0 < d) (j : ℕ) (hx : 0 ≤ x) :
    0 < demand d j x := by unfold demand; positivity

lemma enough {E length x : ℝ} (hd : 0 < d) (j : ℕ)
    (hx : E - length/d ≤ x) :
    E + (ask d (j+1) 0/2+1) + 2 ≤ (demand d j x + length)/d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [add_div,demand,mul_div_cancel_left₀ _ hp.ne']
  unfold ask
  push_cast
  linarith only [hx]

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Mask.Law]
    {g : Gal(K/ℚ)} {C E x : ℝ}

theorem supply (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d)
    (base : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Backs T z B 0) (below : ∀ x ∈ B.carrier, x < 1 / s.b)
    (eq : C * √(log s.m) = E) (hx : deficit d E B.logLength ≤ x) (j : ℕ) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (k : ℕ), Preserves S W ∧ Stored W z D k ∧
      target < D.logLength / d ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + (bill j (demand d j x)+1/2)*n := by
  have u : 0 < 1/(s.b:ℝ) := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  obtain ⟨U,A,kept,holds,low,hl,pay⟩ := patch V (H.global i) j back u below
    (demand_pos hd j (le_trans (le_max_right ..) hx))
  have len := enough hd j (le_trans (le_max_left ..) hx : E-B.logLength/d ≤ x)
  rw [← hl,← eq] at len
  have kept' : Preserves S U := fun _ _ h => kept (keep h)
  obtain ⟨W,D,k,hw,st,done,fee⟩ := extend heat hPF hd (le_refl 0) base den hh width
    eligible kept' holds low len target
  refine ⟨W,D,k,hw,st,done,?_⟩
  rw [neg_zero,exp_zero] at fee
  linarith only [pay,fee]

#print axioms enough
#print axioms supply
end OrbArithmetic.Width
