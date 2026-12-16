import SquareSpectrum

/-! Exact two-copy determinant, with signs retained before any
zero-location assumption. The two orientations come from taking real
parts. A nonreal node contributes a negative self term. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Complex Filter Finset Topology
open scoped ComplexConjugate

/-- Symmetric contribution of two copies to twice a consecutive minor. -/
def pairTerm (v x w y : ℂ) : ℝ :=
  v.re * (w*y^2).re + (v*x^2).re * w.re - 2 * ((v*x).re * (w*y).re)

theorem pair_orientations (v x w y : ℂ) :
    2 * pairTerm v x w y =
      (v*w*(x-y)^2 + v*conj w*(x-conj y)^2).re := by
  simp only [pairTerm,pow_two,add_re,sub_re,mul_re,sub_im,mul_im,conj_re,conj_im]
  ring

theorem pair_diagonal (v x : ℂ) :
    pairTerm v x v x = -2 * ‖v‖^2 * x.im^2 := by
  have h := spectral_minor v x
  rw [pow_zero,pow_one,mul_one] at h
  rw [pairTerm,Complex.sq_norm,normSq_apply]
  linear_combination 2*h

theorem pair_real (v w x y : ℝ) :
    pairTerm v x w y = v*w*(x-y)^2 := by
  simp [pairTerm,← ofReal_pow,← ofReal_mul]
  ring

theorem double_of_series {ι : Type*} {f : ι → ℂ} {x : ι → ℂ} {s : ℕ → ℝ}
    (h : ∀ k : ℕ, HasSum (fun i => (f i * x i ^ k).re) (s k)) :
    HasSum (fun i : ι × ι => pairTerm (f i.1) (x i.1) (f i.2) (x i.2))
      (2*(s 0*s 2 - s 1^2)) := by
  let F := fun (r : ℕ) (i : ι) => (f i * x i ^ r).re
  have hc (r : ℕ) : HasSum (F r) (s r) := h r
  have mult (r t : ℕ) : HasSum (fun i : ι × ι => F r i.1 * F t i.2) (s r*s t) :=
    (hc r).mul (hc t) (summable_mul_of_summable_norm (f:=F r) (g:=F t)
      (hc r).summable.norm (hc t).summable.norm)
  have hh := ((mult 0 2).add (mult 2 0)).sub ((mult 1 1).mul_left 2)
  rw [show 2*(s 0*s 2 - s 1^2) = s 0*s 2 + s 2*s 0 - 2*(s 1*s 1) by ring]
  refine hh.congr_fun fun i => ?_
  simp only [pairTerm,F,pow_zero,mul_one,pow_one]

variable (K : Type) [Field K] [NumberField K]

def filtered (N : ℕ) (p : ℕ → ℝ) (m : ℕ) (i : Copies K) :=
  weight (9/4) (q K i) * q K i ^ m * read N p (q K i) ^ 2

theorem minor_series (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    HasSum (fun i : Copies K × Copies K =>
      pairTerm (filtered K N p m i.1) (q K i.1) (filtered K N p m i.2) (q K i.2))
      (2 * minor (9/4) (atTwo K) N p m) := by
  apply double_of_series (s := fun k => Q (9/4) (atTwo K) N p (m+k))
  intro k
  refine (Q_series K N p (m+k)).congr_fun fun i => ?_
  rw [filtered,pow_add]
  congr 1
  ring

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.minor_series
#print axioms FieldTarget.NewtonReview.SquareTest.pair_orientations
#print axioms FieldTarget.NewtonReview.SquareTest.pair_diagonal
