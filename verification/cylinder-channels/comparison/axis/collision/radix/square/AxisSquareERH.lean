import AxisSquareProof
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
# All-field ERH through the vertical-transport mirror estimate

The crossing assembly is the same as in AxisPriceLaws. It uses the OpenAI
diagonal construction (Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1).
We keep it separate so that its use can be tested independently.
-/

namespace FieldTarget.AxisSquare

open OAI.NumberTheory.Transcendence Tensor Diagonal

theorem of_noCrossing (nc : NoCrossing) : _root_.ExtendedRiemannHypothesis.Statement :=
  AxisSigned.of_mirror_noCrossing nc AxisMirror.mirror

theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  of_noCrossing noCrossing

end FieldTarget.AxisSquare

#check FieldTarget.AxisSquare.supplied_erh
#print axioms FieldTarget.AxisSquare.of_noCrossing
#print axioms FieldTarget.AxisSquare.noCrossing
#print axioms FieldTarget.AxisSquare.supplied_erh
