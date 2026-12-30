import Mathlib

noncomputable section
namespace GreenMeanMark

def mean (l r x y : ℝ) := (l*x+r*y)/(l+r)
def code (l r x y : ℝ) : ℂ := ↑(mean l r x y) + Complex.I * ↑(x-y)

theorem measure (l r x y : ℝ) (hl : 0 < l) (hr : 0 < r) :
    (l+r)*mean l r x y = l*x+r*y :=
  mul_div_cancel₀ _ (add_pos hl hr).ne'

theorem recover (l r x y : ℝ) (hl : 0 < l) (hr : 0 < r) :
    x = mean l r x y + r/(l+r)*(x-y) ∧
    y = mean l r x y - l/(l+r)*(x-y) := by
  unfold mean
  constructor <;> field_simp <;> ring

theorem energy (l r x y : ℝ) (hl : 0 < l) (hr : 0 < r) :
    l*x^2+r*y^2 = (l+r)*mean l r x y ^ 2 + l*r/(l+r)*(x-y)^2 := by
  unfold mean
  field_simp
  ring

theorem components (l r x y : ℝ) :
    (code l r x y).re = mean l r x y ∧ (code l r x y).im = x-y := by
  simp [code]

def w : DualNumber ℂ := DualNumber.eps
def pair (x y : ℂ) : DualNumber ℂ := ⟨x,y⟩
def mark (d : ℝ) : DualNumber ℂ := pair (Complex.I*d) 0 + w

theorem square (d : ℝ) :
    mark d ^ 2 = pair (-(d:ℂ)^2) (2 * (Complex.I * d)) := by
  rw [pow_two (mark d)]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul]
    have e : (mark d).fst = Complex.I * d := by change Complex.I * d + 0 = _; rw [add_zero]
    rw [e, ← pow_two, mul_pow, Complex.I_sq, neg_one_mul]
    rfl
  · rw [DualNumber.snd_mul]
    change _ = 2 * (Complex.I * d)
    have hs : (mark d).snd = 1 := by change (0:ℂ) + 1 = 1; rw [zero_add]
    have hf : (mark d).fst = Complex.I * d := by change Complex.I * d + 0 = _; rw [add_zero]
    rw [hs,hf,mul_one,one_mul,two_mul]

theorem signed (d : ℝ) : ((mark d ^ 2).snd).im / 2 = d := by
  rw [square]
  change (2 * (Complex.I * d)).im / 2 = d
  simp <;> ring

theorem magnitude (d : ℝ) : Real.sqrt (-((mark d ^ 2).fst).re) = |d| := by
  rw [square]
  change Real.sqrt (-(-(d:ℂ)^2).re) = |d|
  rw [← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re, neg_neg, Real.sqrt_sq_eq_abs]

theorem decode (l r x y : ℝ) (hl : 0 < l) (hr : 0 < r) :
    let z := code l r x y
    let d := ((mark z.im ^ 2).snd).im / 2
    x = z.re + r/(l+r)*d ∧ y = z.re - l/(l+r)*d := by
  simp only [signed, (components l r x y).1, (components l r x y).2]
  exact recover l r x y hl hr

#print axioms measure
#print axioms recover
#print axioms energy
#print axioms components
#print axioms square
#print axioms signed
#print axioms magnitude
#print axioms decode
end GreenMeanMark
