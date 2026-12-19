import HelixTorus

/-!
Stereographic view of the unit circular readings. This is a projection of
the two angles. The common radius and the lattice mass are separate data.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin.Chart
open ComplexConjugate
def t : ℝ := Real.sqrt 2
theorem ts : t^2 = 2 := Real.sq_sqrt (by norm_num)
theorem gt : 1 < t := by
  have hh : 0 < t := by unfold t; positivity
  nlinarith [ts]

def r (w : ℂ) : ℝ := 1/(t-w.re)
def x (z w : ℂ) := z.re * r w
def y (z w : ℂ) := z.im * r w
def h (w : ℂ) := w.im * r w
def view (z w : ℂ) := (x z w,y z w,h w)

theorem denom {w : ℂ} (hw : Complex.normSq w = 1) : 0 < t-w.re := by
  rw [Complex.normSq_apply] at hw
  nlinarith [gt,sq_nonneg w.im]

theorem positive {w : ℂ} (hw : Complex.normSq w = 1) : 0 < r w :=
  div_pos one_pos (denom hw)

theorem clear {w : ℂ} (hw : Complex.normSq w = 1) : (t-w.re)*r w = 1 := by
  rw [r,mul_one_div,div_self (denom hw).ne']

theorem rim {z : ℂ} (hz : Complex.normSq z = 1) (w : ℂ) :
    (x z w)^2+(y z w)^2 = (r w)^2 := by
  rw [Complex.normSq_apply] at hz
  unfold x y
  linear_combination (r w)^2*hz

theorem section_circle {w : ℂ} (hw : Complex.normSq w = 1) :
    (r w-t)^2+(h w)^2 = 1 := by
  have he := clear hw
  rw [Complex.normSq_apply] at hw
  unfold h
  linear_combination (r w)^2*hw + (1-(r w)^2)*ts +
    (2*t*r w-((t-w.re)*r w+1))*he

theorem recover {z w : ℂ} (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1) :
    (x z w)^2+(y z w)^2+(h w)^2+1 = 2*t*r w := by
  rw [rim hz]
  linarith only [section_circle hw,ts]

theorem faithful {z w Z W : ℂ} (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hZ : Complex.normSq Z = 1) (hW : Complex.normSq W = 1)
    (he : view z w = view Z W) : z = Z ∧ w = W := by
  simp only [view,Prod.mk.injEq] at he
  obtain ⟨hx,hy,hh⟩ := he
  have ha := recover hz hw
  rw [hx,hy,hh,recover hZ hW] at ha
  have ht : 2*t ≠ 0 := by linarith only [gt]
  have hr := mul_left_cancel₀ ht ha
  have hn := (positive hw).ne'
  simp only [x,y,h,hr] at hx hy hh
  have hb := clear hW
  rw [hr] at hb
  have hc := mul_right_cancel₀ hn (hb.trans (clear hw).symm)
  exact ⟨Complex.ext (mul_right_cancel₀ hn hx) (mul_right_cancel₀ hn hy),
    Complex.ext (by linarith only [hc]) (mul_right_cancel₀ hn hh)⟩

/-- A fixed relative phase C. The two possible senses turn the second
circle with the first or against it. Both lie on ordinary round circles. -/
theorem round {z w C : ℂ} (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hc : Complex.normSq C = 1) {e : ℝ}
    (ha : w.re = C.re*z.re-e*C.im*z.im) (hb : w.im = C.im*z.re+e*C.re*z.im)
    (he : e^2 = 1) :
    h w = C.im*x z w+e*C.re*y z w ∧
    (x z w-C.re)^2+(y z w+e*C.im)^2+(h w)^2 = 2 := by
  constructor
  · unfold h x y
    rw [hb]
    ring
  · have h₀ : C.re*x z w-e*C.im*y z w = w.re*r w := by
      unfold x y
      rw [ha]
      ring
    rw [Complex.normSq_apply] at hc
    linear_combination recover hz hw - 2*h₀ + 2*clear hw + hc + C.im^2*he

theorem together {z C : ℂ} (hz : Complex.normSq z = 1) (hc : Complex.normSq C = 1) :
    let w := C*z
    h w = C.im*x z w+C.re*y z w ∧
    (x z w-C.re)^2+(y z w+C.im)^2+(h w)^2 = 2 := by
  have hw : Complex.normSq (C*z) = 1 := by simp [hc,hz]
  simpa using round hz hw hc (e:=1) (by simp) (by simp;ring) (by norm_num)

theorem opposite {z C : ℂ} (hz : Complex.normSq z = 1) (hc : Complex.normSq C = 1) :
    let w := C*conj z
    h w = C.im*x z w-C.re*y z w ∧
    (x z w-C.re)^2+(y z w-C.im)^2+(h w)^2 = 2 := by
  have hw : Complex.normSq (C*conj z) = 1 := by simp [hc,hz]
  simpa [sub_eq_add_neg] using
    round hz hw hc (e:=-1) (by simp) (by simp;ring) (by norm_num)

#print axioms rim
#print axioms section_circle
#print axioms faithful
#print axioms together
#print axioms opposite
end FieldTarget.CylinderThesis.Ellipse.Spin.Chart
