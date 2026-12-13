"""Build an isolated high-precision port of the archived Gauss interval suppliers."""

from pathlib import Path
import re
import sys

repo = Path(sys.argv[1])
out = Path(sys.argv[2])
fixed = repo / "validation/alpoge-super-zeta"
gauss = repo / "validation/dottie-score/dedekind-mixed-theta"


def part(path, start, end):
    text = path.read_text(encoding="utf-8")
    a = text.index(start)
    return text[a:text.index(end,a)].rstrip() + "\n"


intro = """import Gauss23PrecisePhase
import Discriminant23ThetaScaleDyadic

/-! High-precision port of the historical Gaussian coefficient enclosure.
Directed interval proofs, exp range reduction, and both coefficient soundness
proofs follow the pinned archived sources. Round only the finished coefficients
back to the original 10^24 grid. -/
noncomputable section

namespace FieldTarget.Height32Hi

open Finset Complex
open scoped BigOperators
open private gauss23ThetaCoefficient gauss23_theta_polynomial from DedekindDiscriminant23GaussIntervals
open private gauss23_value_phase from Gauss23SharedCoefficients
"""

iv = part(fixed/"MellinFixedInterval.lean", "def scale", "/-- On the same decimal grid").replace("10^24","10^30")
sound = part(fixed/"MellinFixedIntervalSound.lean", "def Contains", "theorem fitsSample_correct")
elem_prelude = """private def expCoefficient (k : Nat) : Box := fromRatio 1 (k.factorial : ℤ)
def expSmall (a : Box) : Box := widen (horner a (coefficients expCoefficient 0 32)) 1
def expFixed (a : Box) : Box := squareSteps 7 (expSmall (divInt a 128))
"""
elem = part(fixed/"MellinFixedElementary.lean", "private theorem exp_coefficient_contains", "private theorem cos_coefficient_contains")
elem += (part(fixed/"MellinFixedElementary.lean", "private theorem tail26", "private def cosPoly")
         .replace("  rw [← exp_table] at h\n", "").replace("27:", "33:"))
elem = re.sub(r"\b26\b", "32", elem).replace("tail26", "tail32")
old_complex = gauss/"MellinFixedComplexPolynomial.lean"
complex = part(old_complex, "structure ComplexBox", "def mul (a b : ComplexBox)")
complex += part(old_complex, "theorem real_contains", "theorem mul_contains")
complex += part(old_complex, "def sumRange", "def horner (z : ComplexBox)").rsplit("/--",1)[0]
complex = complex.replace("noncomputable section\n", "").replace("MellinFixed.", "Height32Hi.")
complex += "\nend ComplexBox\n"
phase = part(gauss/"Gauss23PrecisePhase.lean", "private def phaseNumerator", "def gauss23PreciseWeightBox")
gauss_iv = gauss/"DedekindDiscriminant23GaussIntervals.lean"
node = """def nodeBox (j : Fin 16) (i : Fin 24) : Box :=
  fromRatio (gauss23NodeNumerator j i) gauss23NodeDenominator

theorem nodeBox_contains (j : Fin 16) (i : Fin 24) :
    Contains (nodeBox j i) (gauss23LogNode j i) :=
  ratio_contains _ (by norm_num [gauss23NodeDenominator, gauss24Denominator])

def thetaScaleBox : Box := ⟨(fromRatio 445815737633141664182226312842035173730 (2^128)).lo,
  (fromRatio 445815737633141664182226312842035173731 (2^128)).hi⟩

theorem thetaScaleBox_contains : Contains thetaScaleBox discriminant23ThetaScale := by
  unfold Contains thetaScaleBox fromRatio ceilDiv scale
  norm_num
  obtain ⟨hL, hU⟩ := discriminant23_thetaScale_dyadic_128
  constructor <;> linarith only [hL, hU]
"""
amplitude = part(gauss_iv, "def gauss23ThetaPolynomialBox", "def gauss23LogWeight")
amplitude += part(gauss_iv, "def gauss23WeightBox", "def gauss23Amplitude (j")
amplitude += part(gauss_iv, "def gauss23AmplitudeBox", "#print axioms")
amplitude = (amplitude.replace("gauss23NodeBox", "nodeBox").replace("gauss23_nodeBox_contains", "nodeBox_contains")
             .replace("discriminant23TightThetaScaleBox", "thetaScaleBox")
             .replace("discriminant23_tightThetaScaleBox_contains", "thetaScaleBox_contains"))
weight = part(gauss/"Gauss23PrecisePhase.lean", "def gauss23PreciseWeightBox", "theorem gauss23_preciseTableValue_contains")
weight = weight.replace("gauss23CachedAmplitudeBox", "gauss23AmplitudeBox")
weight = weight.replace(" := by\n    rw [gauss23_cachedAmplitudeBox_eq]\n    exact gauss23_amplitudeBox_contains j i", " := gauss23_amplitudeBox_contains j i")
weight = weight.replace("Gauss23WeightContains", "WeightContains")
contains = """def WeightContains (t : ℝ) (w : Box × Box) (j : Fin 16) (i : Fin 24) : Prop :=
  Contains w.1 (2 * gauss23Amplitude j i * Real.cos (t * gauss23LogNode j i)) ∧
  Contains w.2 (2 * gauss23Amplitude j i * Real.sin (t * gauss23LogNode j i))
"""
share = gauss/"Gauss23SharedCoefficients.lean"
coeff = part(share, "private def exactScaledNodePower", "private theorem neg_one_pow_parity")
coeff += part(share, "private def valueSampleBox", "def gauss23SharedCoefficient")
coeff = coeff.replace("Gauss23WeightContains", "WeightContains")
last = """abbrev Old := DottieOriented.NativeSpectrum.MellinFixed.Box
abbrev OldComplex := DottieOriented.NativeSpectrum.MellinFixed.ComplexBox

def roundBox (b : Box) : Old := ⟨b.lo / 10^6, ceilDiv b.hi (10^6)⟩

theorem roundBox_contains {b : Box} {x : ℝ} (h : Contains b x) :
    DottieOriented.NativeSpectrum.MellinFixed.Contains (roundBox b) x := by
  obtain ⟨hlo, hhi⟩ := h
  unfold DottieOriented.NativeSpectrum.MellinFixed.Contains roundBox
  have hl := floor_le b.lo (d := 10^6) (by norm_num)
  have hu := le_ceiling b.hi (d := 10^6) (by norm_num)
  norm_num [scale, DottieOriented.NativeSpectrum.MellinFixed.scale] at hlo hhi hl hu ⊢
  exact ⟨by linarith only [hlo, hl], by linarith only [hhi, hu]⟩

def roundComplex (b : ComplexBox) : OldComplex := ⟨roundBox b.re, roundBox b.im⟩

theorem roundValue_contains {m : ℕ} (hm : m ≤ 64)
    (weights : Fin 16 → Fin 24 → Box × Box)
    (hw : ∀ j i, weights j i = gauss23PreciseWeightBox m j i) (k : ℕ) :
    DottieOriented.NativeSpectrum.MellinFixed.ComplexBox.Contains
      (roundComplex (gauss23SharedValueCoefficient weights k)) (gauss23CenteredCoeff false (m : ℝ) k) := by
  have h := gauss23_sharedValueCoefficient_contains weights (m : ℝ)
    (fun j i => by rw [hw]; exact gauss23_preciseWeightBox_contains hm j i) k
  exact ⟨roundBox_contains h.1, roundBox_contains h.2⟩

end FieldTarget.Height32Hi

#print axioms FieldTarget.Height32Hi.roundValue_contains
"""

(out/"Gauss23Height32Precision.lean").write_text("\n".join([
    intro, iv, sound, elem_prelude, elem, complex, node, amplitude, phase,
    contains, weight, coeff, last,
]), encoding="utf-8")
