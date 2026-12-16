import DottieMarks
import LiuRotor

/-! The original J axis and the ordered dual rotor supply a signed
complex mark for any Hamilton quaternion, including the Dottie family. -/
noncomputable section
namespace FieldTarget.Spire
open PrimeHorn PrimePairs

theorem original_axis : TwistPaint.J = axisJ := rfl

def rotorPair (x : H) : ℂ × ℂ :=
  let m := LiuRotor.mark TwistPaint.J x
  (flat m.fst,flat m.snd)

theorem rotorPair_read (x : H) :
    rotorPair x = (⟨x.re,-x.imI⟩,⟨-x.imJ,x.imK⟩) := by
  dsimp only [rotorPair]
  rw [(LiuRotor.components _ _).1,(LiuRotor.components _ _).2]
  apply Prod.ext <;> apply Complex.ext <;> simp [paint,flat,TwistPaint.J]

def undo (m : ℂ × ℂ) : H := ⟨m.1.re,-m.1.im,-m.2.re,m.2.im⟩

theorem rotor_inverse (x : H) : undo (rotorPair x) = x := by
  rw [rotorPair_read]
  simp [undo]

theorem rotor_pair_inverse (y a b c : ℝ) :
    let z := point y a b c
    let x := undo (rotorPair z.1)
    (x,-param 1 * x) = z := by
  intro z x
  dsimp only [x,z]
  rw [rotor_inverse,← quarter_turn]

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.rotor_inverse
#print axioms FieldTarget.Spire.rotor_pair_inverse
