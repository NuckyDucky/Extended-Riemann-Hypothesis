import DottieRecursive
import CylinderPlanimeter

/-!
Two independent central square-zero marks give w = ε₁ + ε₂.
A jet a + w b + w² c is recorded as ((a,b),(b,c+c)).
-/
noncomputable section
namespace FieldTarget.Spire.Second
open Wind

abbrev R := DualNumber D
def jet (a b c : H) : R := ⟨box a b,box b (c+c)⟩

theorem jet_inj {a b c d e f : H} :
    jet a b c = jet d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    have h₁ : a = d := congrArg (fun z : R => z.fst.fst) h
    have h₂ : b = e := congrArg (fun z : R => z.fst.snd) h
    have h₃ : c+c = f+f := congrArg (fun z : R => z.snd.snd) h
    refine ⟨h₁,h₂,?_⟩
    apply Quaternion.ext
    · have := congrArg QuaternionAlgebra.re h₃
      simp at this
      linarith
    · have := congrArg QuaternionAlgebra.imI h₃
      simp at this
      linarith
    · have := congrArg QuaternionAlgebra.imJ h₃
      simp at this
      linarith
    · have := congrArg QuaternionAlgebra.imK h₃
      simp at this
      linarith
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem jet_mul (a b c d e f : H) :
    jet a b c * jet d e f = jet (a*d) (a*e+b*d) (a*f+b*e+c*d) := by
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext
    · rfl
    · change (box a b * box d e).snd = _
      rw [DualNumber.snd_mul]
      rfl
  · rw [DualNumber.snd_mul]
    change box a b * box e (f+f) + box b (c+c) * box d e = _
    apply TrivSqZeroExt.ext
    · rfl
    · rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul,DualNumber.snd_mul]
      change a*(f+f)+b*e+(b*e+(c+c)*d) = (a*f+b*e+c*d)+(a*f+b*e+c*d)
      noncomm_ring

theorem jet_add (a b c d e f : H) :
    jet a b c + jet d e f = jet (a+d) (b+e) (c+f) := by
  apply TrivSqZeroExt.ext
  · rfl
  · apply TrivSqZeroExt.ext
    · rfl
    · change c+c+(f+f) = (c+f)+(c+f)
      abel

theorem jet_zero : jet 0 0 0 = 0 := by simp only [jet,add_zero];rfl
theorem jet_one : jet 1 0 0 = 1 := by simp only [jet,add_zero];rfl

def w : R := jet 0 1 0
def put (x : H) : R := jet x 0 0
def I : H := ⟨0,1,0,0⟩
def stroke (x : H) : R := 1 + w * put x

theorem w_sq : w^2 = jet 0 0 1 := by simp [w,pow_two,jet_mul]
theorem w_sq_ne : w^2 ≠ 0 := by rw [w_sq,← jet_zero,ne_eq,jet_inj]; simp
theorem w_cube : w^3 = 0 := by rw [pow_succ,w_sq,w,jet_mul]; simp [jet_zero]
theorem wi : (w * put I)^2 = -(w^2) := by
  have hi : I*I = -1 := by apply Quaternion.ext <;> norm_num [I]
  apply eq_neg_of_add_eq_zero_left
  rw [w_sq,w,put,jet_mul,pow_two,jet_mul,jet_add]
  simp [hi,jet_zero]

theorem wwi : w * (w * put I) = jet 0 0 I := by simp [w,put,jet_mul]
theorem wwi_ne : w * (w * put I) ≠ 0 := by
  rw [wwi,← jet_zero,ne_eq,jet_inj]
  intro e
  have h := congrArg QuaternionAlgebra.imI e.2.2
  simp [I] at h

theorem stroke_eq (x : H) : stroke x = jet 1 x 0 := by
  rw [stroke,w,put,← jet_one,jet_mul,jet_add]
  simp

theorem append (a b x : H) :
    jet 1 a b * stroke x = jet 1 (a+x) (b+a*x) := by
  rw [stroke_eq,jet_mul]
  simp only [one_mul,mul_one,mul_zero,zero_add]
  rw [add_comm x a,add_comm (a*x) b]

theorem opposite : stroke I * stroke (-I) = 1 + w^2 := by
  have hi : I*I = -1 := by apply Quaternion.ext <;> norm_num [I]
  rw [stroke_eq,append,w_sq]
  simp only [mul_neg,hi,neg_neg,zero_add,add_neg_cancel]
  rw [← jet_one,jet_add]
  simp

#print axioms jet_mul
#print axioms w_sq_ne
#print axioms w_cube
#print axioms wi
#print axioms wwi_ne
#print axioms opposite
end FieldTarget.Spire.Second
