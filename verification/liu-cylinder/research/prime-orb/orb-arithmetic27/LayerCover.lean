import LayerGrid

/-! ## The same installed sensors will also supply the final backing band -/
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

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}
variable {K L : Type} [Field K] [NumberField K] {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {V : View Plane L} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}
  {C E F τ : ℝ} {D : ℕ}

abbrev Node := (i : Fin N) × Fin (R.size i)
def panel (z : Fin n → L → 𝓞 K) : Sensors (𝓞 K) L where
  I := R.Node × Fin n
  tent a := roof (rad R.pos a.1.1) (R.batch a.1.1 a.1.2) a.1.1
  z a := z a.2

omit [NumberField K] in
lemma backed (z : Fin n → L → 𝓞 K) (I : Finset (Fin N)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ (R.band I).carrier, ∀ l, ∃ j ∈ I, ∃ a : (R.panel z).I,
      (R.panel z).z a = z l ∧
      ∀ y : ℝ, 0 < y → |log y - log x| ≤ η → ledge j*y ≤ ((R.panel z).tent a).W y := by
  obtain ⟨δ,hδ,hd⟩ := R.buffer
  refine ⟨δ,hδ,?_⟩
  intro x hx l
  obtain ⟨j,hj,mem⟩ := R.loc hx
  obtain ⟨k,hk⟩ := R.near_center mem
  refine ⟨j,hj,(⟨j,k⟩,l),rfl,?_⟩
  intro y hy h
  exact lower_bound R.pos (R.batch j k) j hy
    ((abs_sub_le _ (log x) _).trans (by
      change |log y-log x|+|log x-R.center j k| ≤ _
      linarith only [h,hk,hd j]))

omit [NumberField K] in
lemma backs (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) :
    Backs (S ++ R.panel z) z (R.band Finset.univ) 0 := by
  obtain ⟨η,hη,k⟩ := R.backed z Finset.univ
  refine ⟨η,hη,?_⟩
  intro x hx l
  obtain ⟨j,_,a,e,t⟩ := k x hx l
  refine ⟨(R.panel z).tent a,?_,fun y hy hn => (mul_le_mul_of_nonneg_right
    ((slope_high 0).trans (ledge_min j)) hy.le).trans (t y hy hn)⟩
  rw [← e]
  exact ((R.panel z).has a).inr S

lemma below (hot : R.Runs (HighPoint s d (primeWeight g) F))
    (h : x ∈ (R.band I).carrier) : x ≤ s.b / s.X := by
  obtain ⟨j,_,h'⟩ := R.loc h
  simpa only [exp_log ((R.band I).pos_of_mem h)] using (hot j _ (R.trimmed h')).1

lemma cap (hot : R.Runs (HighPoint s d (primeWeight g) F))
    (i : Fin N) (k : Fin (R.size i)) : (R.batch i k).scale ≤ s.b / s.X :=
  (hot i _ (R.trimmed (R.center_mem i k))).1
end Row

#print axioms Row.backed
#print axioms Row.backs
#print axioms Row.below
#print axioms Row.cap
end OrbArithmetic.Layers
