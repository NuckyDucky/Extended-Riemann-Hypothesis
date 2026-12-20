import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
A square-zero coefficient records the logarithmic weight.  Multiplicativity
of the painted convolution makes two nontrivial coprime factors kill the
entire result.  The raw form uses the natural logarithm at the second index.
-/
noncomputable section
namespace Scott.EllipseLog
open ArithmeticFunction TrivSqZeroExt

def paint (f : ArithmeticFunction ℝ) (t : ℝ) : ArithmeticFunction (DualNumber ℝ) :=
  ⟨fun k => ⟨f k, t * f k * Real.log k⟩, by
    apply TrivSqZeroExt.ext <;> simp⟩

theorem paint_real (f : ArithmeticFunction ℝ) (t : ℝ) (k : ℕ) :
    (paint f t k).fst = f k := rfl

theorem paint_sign (f : ArithmeticFunction ℝ) (t : ℝ) (k : ℕ) :
    (paint f t k).snd = t * f k * Real.log k := rfl

theorem paint_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (t : ℝ) :
    (paint f t).IsMultiplicative := by
  constructor
  · apply TrivSqZeroExt.ext <;> simp [paint_real,paint_sign,hf.map_one]
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  apply TrivSqZeroExt.ext
  · rw [fst_mul,paint_real,paint_real,paint_real,hf.map_mul_of_coprime hab]
  · rw [DualNumber.snd_mul,paint_sign,paint_sign,paint_sign,paint_real,paint_real,
      hf.map_mul_of_coprime hab,Nat.cast_mul,Real.log_mul (by exact_mod_cast ha)
        (by exact_mod_cast hb)]
    ring

def weighted (u f : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal, u z.1 * f z.2 * Real.log z.2

def convolution (u f : ArithmeticFunction ℝ) := paint u 0 * paint f 1

theorem project (u f : ArithmeticFunction ℝ) (n : ℕ) :
    (convolution u f n).fst = (u*f) n ∧ (convolution u f n).snd = weighted u f n := by
  unfold convolution weighted
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,fst_sum,snd_sum]
  simp only [fst_mul,DualNumber.snd_mul,paint_real,paint_sign,zero_mul,one_mul,add_zero,
    mul_assoc,and_self]

variable {u f : ArithmeticFunction ℝ}

theorem combine (hu : u.IsMultiplicative) (hf : f.IsMultiplicative) {m n : ℕ}
    (h : m.Coprime n) :
    weighted u f (m*n) = (u*f) m * weighted u f n + weighted u f m * (u*f) n := by
  have hk : (convolution u f).IsMultiplicative := (paint_mult hu 0).mul (paint_mult hf 1)
  rw [← (project u f _).2,hk.map_mul_of_coprime h,DualNumber.snd_mul,
    (project u f _).1,(project u f _).2,(project u f _).1,(project u f _).2]

theorem composite_zero (hu : u.IsMultiplicative) (hf : f.IsMultiplicative)
    (hi : u*f = 1) {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (h : m.Coprime n) :
    weighted u f (m*n) = 0 := by
  rw [combine hu hf h,hi,one_apply_ne hm.ne',one_apply_ne hn.ne',zero_mul,mul_zero,zero_add]

theorem center {n : ℕ} (hi : u*f = 1) (hn : n ≠ 1) (a : ℝ) :
    (∑ z ∈ n.divisorsAntidiagonal,
      u z.1 * f z.2 * (Real.log z.2 - a)) = weighted u f n := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hz := congrArg (fun g : ArithmeticFunction ℝ => g n) hi
  change (u*f) n = (1 : ArithmeticFunction ℝ) n at hz
  rw [ArithmeticFunction.mul_apply,one_apply_ne hn] at hz
  rw [hz,zero_mul,sub_zero]
  rfl

#print axioms paint_mult
#print axioms project
#print axioms combine
#print axioms composite_zero
#print axioms center
end Scott.EllipseLog
