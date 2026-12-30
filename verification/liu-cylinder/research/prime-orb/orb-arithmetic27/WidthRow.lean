import WidthJoint
import LayerInstall

/-! ## Credit for disjoint intervals of actual prime excess -/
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



open OrbArithmetic.Points
open OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {s : Scale Q.q sa} {E τ : ℝ} {g : Gal(K/ℚ)}

omit [IsGalois ℚ K] in
theorem from_row {c : ℝ} {N D : ℕ} (R : Row c N)
    (hD : 2 ≤ D) (sup : Supports c (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) D)
    (ht : 0 ≤ τ)
    (runs : R.Runs (HighPoint s (Module.finrank ℚ K) (primeWeight g⁻¹)
      (E+(toll c (Module.finrank ℚ K) D+τ)))) :
    Start (Q := Q) s g E (deficit (Module.finrank ℚ K) E ((∑ i, R.width i)-1))
      (1/(s.b:ℝ)^39 + exp (-τ)) := by
  intro A _ _ H i hPF L _ _ n _ V S z b hh hz ch el eq
  refine ⟨_,_,fun _ _ h => h.inl _,R.backs S z,fun _ hx => R.deep runs (I := Finset.univ) hx,?_,
    R.cost Gain.thermal hPF Module.finrank_pos hD ht sup runs hh hz ch el eq⟩
  exact max_le_max (sub_le_sub_left
    (div_le_div_of_nonneg_right R.length (Nat.cast_nonneg _)) E) le_rfl

theorem from_band (ht : 0 ≤ τ)
    (high : BandExcess s g (E + τ + Layers.overhead K sa)) :
    Start (Q := Q) s g E (deficit (Module.finrank ℚ K) E (s.H.logLength-1))
      (1/(s.b:ℝ)^39 + exp (-τ)) := by
  let d := Module.finrank ℚ K
  let D := (spacing K sa).choose
  have hot (u : ℝ) (hu : u ∈ s.H.carrier) :
      HighPoint s d (primeWeight g⁻¹) (E+(toll sa.c d D+τ)) (log (u/s.X)) := by
    unfold HighPoint
    rw [exp_log (div_pos (s.H.pos_of_mem hu) s.X_pos)]
    refine ⟨div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le,?_⟩
    exact high.mono (by unfold Layers.overhead D d; linarith) u hu
  obtain ⟨N,R,runs,sz⟩ := translated s hot
  rw [← sz]
  intro A _ _ H i hPF L _ _ n _ V S z b hh hz ch el eq
  exact from_row (Q := Q) (g := g) (E := E) R (spacing K sa).choose_spec.1
    (spacing K sa).choose_spec.2 ht runs H i hPF hh hz ch el eq

theorem partial_joint {C j : ℕ} (ok : Ready Q (C+j) s) (he : 0 ≤ E)
    (ht : 0 ≤ τ) (high : BandExcess s g (E + τ + Layers.overhead K sa))
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hPF : H.ProductFormulaAt i)
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s C V lows y)
    (narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + E))
    (J : ColdPrice (ZMod Q.q)) (hred : IsReduction (H.global i) Q.res J) {β : Type}
    (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict i) J V lows n f ≤
      1/(s.m:ℝ)^j + (1/(s.b:ℝ)^39 + exp (-τ)) +
      Width.cost (Module.finrank ℚ K) (deficit (Module.finrank ℚ K) E (s.H.logLength-1)) + 1/2 :=
  Width.joint ok g he (from_band ht high) hPF adm narrow hred f hf

#print axioms from_row
#print axioms from_band
#print axioms partial_joint
end OrbArithmetic.Width
