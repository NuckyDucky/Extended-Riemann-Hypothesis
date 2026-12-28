import WidthRuns

/-! ## A drop inside one of the prescribed prime windows -/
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



open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

variable {s : Scale q sa} {c E : ℝ}

/-- The component lengths need have no upper bound. Only their minimum is prescribed. -/
theorem RunBound.patch (h : RunBound K s E) (hc : 0 < c)
    {I : Type} [Fintype I] (l w : I → ℝ) (lo : ∀ i, c ≤ w i)
    (dis : ∀ i j, i ≠ j → l i+w i ≤ l j ∨ l j+w j ≤ l i)
    (dom : ∀ i, exp (l i+w i) ≤ s.b/s.X)
    (long : ceiling (Module.finrank ℚ K) E ≤ ∑ i, w i) (g : Gal(K/ℚ)) :
    ∃ i, ∃ x ∈ Set.Icc (l i) (l i+w i),
      s.core.weight (exp x) (primeWeight g) <
        log q / Module.finrank ℚ K + (E + surcharge K hc)/s.m := by
  by_contra! all
  have high (i : I) (x : ℝ) (hx : x ∈ Set.Icc (l i) (l i + w i)) :
      HighPoint s (Module.finrank ℚ K) (primeWeight g) (E+surcharge K hc) x :=
    ⟨(exp_le_exp.mpr hx.2).trans (dom i),all i x hx⟩
  obtain ⟨N,R,runs,sz⟩ := Layers.partition hc l w lo dis high
  exact (h hc R g runs).not_ge (long.trans_eq sz.symm)

theorem RunBound.band (h : RunBound K s E)
    (long : ceiling (Module.finrank ℚ K) E ≤ s.H.logLength) (g : Gal(K/ℚ)) :
    ∃ u ∈ s.H.carrier, s.core.weight (u/s.X) (primeWeight g) <
      log q / Module.finrank ℚ K + (E+surcharge K sa.c_pos)/s.m := by
  by_contra! all
  have high (u : ℝ) (hu : u ∈ s.H.carrier) :
      HighPoint s (Module.finrank ℚ K) (primeWeight g)
        (E+surcharge K sa.c_pos) (log (u/s.X)) := by
    unfold HighPoint
    rw [exp_log (div_pos (s.H.pos_of_mem hu) s.X_pos)]
    exact ⟨div_le_div_of_nonneg_right (s.regH.subset hu).2 s.X_pos.le,all u hu⟩
  obtain ⟨N,R,runs,sz⟩ := translated s high
  exact (h sa.c_pos R g runs).not_ge (long.trans_eq sz.symm)

theorem uniform_drop (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (B D : ℕ) (E : ℝ), 0 < E ∧
      ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → (log s.m)^D ≤ s.b →
        RunBound K s E := by
  obtain ⟨E,he,h⟩ := bounded_runs Q hq
  obtain ⟨B,D,hb⟩ := Varying.cutoff h
  exact ⟨B,D,E,he,hb⟩

#print axioms RunBound.patch
#print axioms RunBound.band
#print axioms uniform_drop
end OrbArithmetic.Width
