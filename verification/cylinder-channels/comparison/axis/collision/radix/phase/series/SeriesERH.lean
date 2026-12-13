import RootedComparison
import SeriesTower
import AxisMirror
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

/-!
# From convergent series and cylinder matrix products to the all-field theorem

The host, patch and two compression phases are from OpenAI math,
Tensor/Diagonal (Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1).
This specializes the argument of Final.lean directly to a list of cylinder
matrix offers. The product obstruction alone is passed to the field side.
-/

namespace FieldTarget.Series
open Filter NumberField PrimePairs
open OAI.NumberTheory.Transcendence Tensor Diagonal

/-- Every choice of code is defeated at once on unboundedly many widths.
The two cuts need precisely the same scale, host and final input. -/
theorem matrix_obstruction : RootedPrice.Obstruction := by
  by_contra fail
  have patch := CrossingImpliesPatch.assemblyStep (by
    intro A D hD
    refine ⟨2*A+9, ?_⟩
    have good : ∀ᶠ w : ℕ in atTop, RootedPrice.Fit A D w := by
      by_contra bad
      exact fail ⟨A,D,hD,not_eventually.mp bad⟩
    exact good.mono fun _ h => RootedPrice.local_rule h)
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have comp := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep patch
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  obtain ⟨a,cut⟩ := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso comp
  obtain ⟨b,recut⟩ := Recut.assemblyStep comp
  obtain ⟨s,large⟩ := Scale.exists_large (max a b)
  obtain ⟨F,hfast,switch⟩ := Host.assemblyStep s
  obtain ⟨A,small,fast,before⟩ := cut s ((max_le_iff.mp large).1) F hfast
  obtain ⟨B,hsize,hrun,after⟩ := recut s ((max_le_iff.mp large).2) A small fast
  obtain ⟨x,jump⟩ := switch B hsize hrun
  have h := ((before x).trans (after x)).diag jump
  norm_num at h

/-- Fix the field and digit prime once. The collision with the analytic
reading will pick the parameters, power and direction in that order. -/
theorem control_of_matrix (h : RootedPrice.Obstruction) : AxisSparse.Control := by
  intro K _ _ _
  obtain ⟨Q,wins⟩ := AxisCollision.wins h AxisMirror.mirror K
  refine ⟨Q.q,Q.prime_q,AxisCofinal.control Q ?_⟩
  intro P
  obtain ⟨C,late⟩ := wins P
  exact ⟨C,(AxisCofinal.fibres Q.prime_q.one_lt late).frequently⟩

theorem supplied_line : Line :=
  line (control_of_matrix matrix_obstruction)

/-- Use any convergent set of exact rational readings to identify the
pole-removed corrected root sum, and include all positive-real-part zeros. -/
theorem supplied_roots {H : ℂ → ℂ} (hd : Differentiable ℂ H) {c : ℂ}
    (hit : ∃ᶠ u in nhdsWithin c {c}ᶜ,
      1/2 < u.re ∧ u.re < 1 ∧ H u = (2*u-1)*raw u)
    {s : ℂ} (hp : 0 < s.re) (hz : H s = 0) : s.re = 1/4 := by
  apply supplied_line ℚ (H := H) _ hp hz
  exact ⟨hd,c,hit.mono fun u ⟨lo,hi,eq⟩ => ⟨lo,hi,eq.trans (rational_sample lo).symm⟩⟩

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion supplied_line

end FieldTarget.Series

#check FieldTarget.Series.supplied_erh

#print axioms FieldTarget.Series.matrix_obstruction
#print axioms FieldTarget.Series.control_of_matrix
#print axioms FieldTarget.Series.supplied_line
#print axioms FieldTarget.Series.supplied_roots
#print axioms FieldTarget.Series.supplied_erh
