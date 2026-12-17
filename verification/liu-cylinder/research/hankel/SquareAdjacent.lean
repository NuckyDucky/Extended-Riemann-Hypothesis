import SquareMoves
/-! Adjacent entries for one polynomial. The sign and determinant may use
unrelated shifts. This isolates the two arithmetic inequalities. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric
def Q (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :=
  (block a b N p m).re
def minor (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :=
  Q a b N p m * Q a b N p (m+2) - (Q a b N p (m+1))^2

def Signs (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), ∃ m : ℕ, 0 ≤ Q a b N p m
def Minors (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), ∃ m : ℕ, 0 ≤ minor a b N p m

theorem Q_real (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    Q a b N p m = ∑ i ∈ range N, ∑ j ∈ range N,
      p i*p j*((b (m+i+j)).re-a*(b (m+i+j+1)).re) := by
  simp [Q,block,Complex.re_sum,Complex.mul_re]

theorem signs_late {a : ℝ} {b : ℕ → ℂ} (h : Signs a b) (N : ℕ) (p : ℕ → ℝ) (M : ℕ) :
    ∃ m ≥ M, 0 ≤ Q a b N p m := by
  obtain ⟨m,hm⟩ := h (M+N) (pad M p)
  exact ⟨m+2*M,by omega,by simpa only [Q,padded] using hm⟩

theorem minors_late {a : ℝ} {b : ℕ → ℂ} (h : Minors a b) (N : ℕ) (p : ℕ → ℝ) (M : ℕ) :
    ∃ m ≥ M, 0 ≤ minor a b N p m := by
  obtain ⟨m,hm⟩ := h (M+N) (pad M p)
  exact ⟨m+2*M,by omega,by simpa only [minor,Q,padded,
    show m+1+2*M=m+2*M+1 by omega,show m+2+2*M=m+2*M+2 by omega] using hm⟩

theorem spectral_minor (w z : ℂ) :
    (w * z^0).re * (w * z^2).re - (w * z^1).re^2 =
    -(w.re^2+w.im^2)*z.im^2 := by
  simp only [pow_zero,pow_one, mul_one, pow_two,Complex.mul_re,Complex.mul_im]
  ring1

theorem negative_minor {w z : ℂ} (hw : w ≠ 0) (hz : conj z ≠ z) :
    (w * z^0).re * (w * z^2).re - (w * z^1).re^2 < 0 := by
  rw [spectral_minor]
  have hi : z.im ≠ 0 := by
    intro e
    exact hz (Complex.ext (Complex.conj_re _) (by simp [e]))
  have hp : 0 < w.re^2+w.im^2 := by
    rcases eq_or_ne w.re 0 with h|h
    · have h' : w.im ≠ 0 := fun j => hw (Complex.ext h j)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h')
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (sq_pos_of_ne_zero hi)

theorem normalized_det {a d : ℝ} {b : ℕ → ℂ} {N m : ℕ} {p : ℕ → ℝ}
    (h : 0 ≤ minor a b N p m) :
    0 ≤ d^(m+0)*Q a b N p (m+0) * (d^(m+2)*Q a b N p (m+2)) -
      (d^(m+1)*Q a b N p (m+1))^2 := by
  convert mul_nonneg (sq_nonneg (d^(m+1))) h using 1
  simp only [minor,Nat.add_zero,pow_add]
  ring1

theorem projection_limit {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    {z u : ℂ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hph : Tendsto (fun j => ((d:ℂ) * z)^m j) atTop (𝓝 u))
    {N : ℕ} {v : ℕ → ℝ} (hv : isolates (s.image (node a)) z N v 1)
    (hn : conj z ≠ z) (k : ℕ) :
    Tendsto (fun j => d^(m j+k) * Q a b N v (m j+k)) atTop
      (𝓝 (mass s a z w * (weight a z * u * ((d:ℂ)*z)^k).re)) := by
  have hm' := (tendsto_add_atTop_nat k).comp hm
  have err := (Complex.continuous_re.tendsto _).comp ((row_error hd ht N v).comp hm')
  have good := ((Complex.continuous_re.tendsto _).comp
    ((hph.const_mul (weight a z)).mul_const (((d:ℂ)*z)^k))).const_mul (mass s a z w)
  have hb := err.add good
  rw [Complex.zero_re,zero_add] at hb
  apply hb.congr' (.of_forall fun j => ?_)
  simp only [Function.comp_def,Complex.sub_re]
  rw [isolated s w a d z 1 (m j+k) N v hv]
  have hq : packet a d z (mark z 1) (m j+k) =
      weight a z * ((d:ℂ)*z)^m j * ((d:ℂ)*z)^k := by
    simp [packet,mark,hn,pow_add,mul_assoc]
  rw [hq,sub_add_cancel,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.projection_limit
#print axioms FieldTarget.NewtonReview.SquareTest.negative_minor
