import DottieCircle

/-!
Order conventions. The complex recurrence embeds as a literal restriction.
Replacing a sum by an ordered product or changing which axis multiplies
on the left is a separate operation. A necessary condition for a signed
word to close away from the starting plane only uses its length.
-/
noncomputable section
namespace FieldTarget.Spire
open SuperZeta

abbrev put := Quaternion.ofComplex

theorem exp_put (z : ℂ) : put (Complex.exp z) = NormedSpace.exp (put z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp put (put.toLinearMap.continuous_of_finiteDimensional) z

theorem restriction (L P Q : ℂ) :
    step (put L) (put P,put Q) =
      (put (Reciprocal.step L (P,Q)).1,put (Reciprocal.step L (P,Q)).2) := by
  simp only [step,Reciprocal.step,exp_put,map_mul,map_neg]

/-- Independently specified exponents must give the same left lift. -/
theorem witness (L U V : H) :
    U = L * NormedSpace.exp V ∧ V = -L * NormedSpace.exp U ↔
      U * NormedSpace.exp (-V) = L ∧ -(V * NormedSpace.exp (-U)) = L := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  have cancel (x : H) : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl x).neg_right,add_neg_cancel,
      NormedSpace.exp_zero]
  have rev (x : H) : NormedSpace.exp (-x) * NormedSpace.exp x = 1 := by
    simpa only [neg_neg] using cancel (-x)
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by rw [h,mul_assoc,cancel,mul_one],by rw [g,mul_assoc,cancel,mul_one,neg_neg]⟩
  · rintro ⟨h,g⟩
    exact ⟨by rw [← h, mul_assoc,rev,mul_one],by rw [← g,neg_neg,mul_assoc,rev,mul_one]⟩

theorem opposite_exponents (L U : H) (hL : L ≠ 0)
    (h : U = L * NormedSpace.exp (-U)) (g : -U = -L * NormedSpace.exp U) :
    NormedSpace.exp U = NormedSpace.exp (-U) ∧ (NormedSpace.exp U)^2 = 1 := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  rw [neg_mul,neg_inj] at g
  have e := mul_left_cancel₀ hL (g.symm.trans h)
  refine ⟨e,?_⟩
  calc
    _ = NormedSpace.exp U * NormedSpace.exp (-U) := by rw [pow_two,← e]
    _ = 1 := by rw [← NormedSpace.exp_add_of_commute (Commute.refl U).neg_right,
      add_neg_cancel,NormedSpace.exp_zero]

def normal (x : H) : ℂ := ⟨x.imJ,x.imK⟩

def gain (x : H) : ℝ := Real.exp x.re * (Real.sin ‖x.im‖ / ‖x.im‖)

theorem normal_exp (x : H) :
    normal (NormedSpace.exp x) = (gain x : ℂ) * normal x := by
  apply Complex.ext <;>
    simp only [normal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] <;>
    simp [gain,Quaternion.exp_eq,← Real.exp_eq_exp_ℝ] <;> ring

theorem normal_left (L : ℂ) (x : H) :
    normal (put L * x) = L * normal x := by
  apply Complex.ext <;> simp [normal,put]

/-- False denotes a minus sign. The first list entry acts first. -/
def run (L : ℂ) : List Bool → H → H
  | [],x => x
  | b::w,x => run L w (NormedSpace.exp (put (if b then L else -L) * x))

theorem append (L : ℂ) (u v : List Bool) (x : H) :
    run L (u ++ v) x = run L v (run L u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

theorem normal_word (L : ℂ) (w : List Bool) (x : H) :
    ∃ c : ℝ, normal (run L w x) = c * L^w.length * normal x := by
  induction w generalizing x with
  | nil => exact ⟨1,by simp [run]⟩
  | cons b w ih =>
    let z := put (if b then L else -L) * x
    obtain ⟨c,hc⟩ := ih (NormedSpace.exp z)
    refine ⟨if b then c*gain z else -(c*gain z),?_⟩
    rw [run,List.length_cons,pow_succ,hc,normal_exp,show normal z =
        (if b then L else -L) * normal x from normal_left _ _]
    cases b <;> simp <;> ring

theorem closure_condition (L : ℂ) (w : List Bool) (x : H)
    (h : run L w x = x) (hx : ¬plane x) : (L ^ w.length).im = 0 := by
  obtain ⟨c,hc⟩ := normal_word L w x
  have hn : normal x ≠ 0 := by simpa [normal,Complex.ext_iff,plane] using hx
  rw [h] at hc
  have he : (c : ℂ) * L^w.length = 1 := mul_right_cancel₀ hn (hc.symm.trans (one_mul _).symm)
  have h0 : c ≠ 0 := by intro e; simp [e] at he
  have ht := congrArg Complex.im he
  simpa [h0] using ht

/-- All eight three-letter choices, including +-- and -++, obey this. -/
theorem three_letters (y : ℝ) (hy : y ≠ 0) (a b c : Bool) (x : H)
    (h : run (Complex.I * y) [a,b,c] x = x) : plane x := by
  by_contra hx
  have ht := closure_condition _ _ _ h hx
  change ((Complex.I * (y:ℂ))^3).im = 0 at ht
  rw [mul_pow,show Complex.I^3 = -Complex.I by
      rw [show (3:ℕ)=2+1 by decide,pow_succ,Complex.I_sq,neg_one_mul]] at ht
  simp [← Complex.ofReal_pow,hy] at ht

theorem pair_return (L : ℂ) (x y : H) :
    step (put L) (step (put L) (x,y)) =
      (run L [false,true] x, run L [true,false] y) := by
  simp only [step,run,map_neg, Bool.false_eq_true,ite_false,ite_true]

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.restriction
#print axioms FieldTarget.Spire.witness
#print axioms FieldTarget.Spire.opposite_exponents
#print axioms FieldTarget.Spire.closure_condition
#print axioms FieldTarget.Spire.three_letters
#print axioms FieldTarget.Spire.pair_return
