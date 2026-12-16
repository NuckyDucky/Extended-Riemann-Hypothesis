import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Coordinates shared by the factorial phase, the marked Dottie height,
and the archived quartic disk. The height definitions agree verbatim with
the original SuperZeta/FactorialPhase.lean at 7053444979826a20e4393085454a38835602c48f. -/

namespace SuperZeta.StirlingCorrection
open Real
noncomputable section

/-- The exact squared horizontal-to-vertical ratio of the archived witnesses. -/
def witnessRatio : ℝ := (0.00000004749479070945369 / 0.509892982511772)^2

def heightDelta : ℝ := 160 * log (1+witnessRatio)

def dottieHeight : ℝ := 2*π/heightDelta

theorem heightDelta_pos : 0 < heightDelta := by
  have h : 1 < 1+witnessRatio := by norm_num [witnessRatio]
  unfold heightDelta
  exact mul_pos (by norm_num) (log_pos h)

end
end SuperZeta.StirlingCorrection

namespace QuarticModel

/-- The archived right-circle center with a variable reference height. -/
noncomputable def archivedRightCenter (T : ℝ) : ℂ := ⟨33/64,T-1/512⟩

end QuarticModel
