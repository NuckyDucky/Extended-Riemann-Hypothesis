import SquareProbe
import LiuNewtonShell
/-! The second Hankel test and a weakening to shifted blocks. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate


def Hankel (b : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ (N : ℕ) (v : ℕ → ℝ), 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
    v i * v j * (b (i+j) - a * b (i+j+1))

def block (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (v : ℕ → ℝ) (m : ℕ) : ℂ :=
  ∑ i ∈ range N, ∑ j ∈ range N,
    (v i:ℂ) * (v j:ℂ) * (b (m+i+j) - a * b (m+i+j+1))

def Late (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ N M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ v : ℕ → ℝ, 0 ≤ (block a b N v (2*n)).re

theorem shifted {b : ℕ → ℂ} {a : ℝ} (h : Hankel (fun n => (b n).re) a) :
    ∀ N n : ℕ, ∀ v : ℕ → ℝ, 0 ≤ (block a b N v (2*n)).re := by
  intro N n v
  let f : ℕ → ℝ := fun i => if i < n then 0 else v (i - n)
  have hf (i : ℕ) (hi : i ∈ range n) : f i = 0 := ite_eq_left (mem_range.mp hi)
  have hg (i : ℕ) : f (n+i) = v i := by simp [f]
  have hh := h (n+N) f
  rw [sum_range_add, sum_eq_zero (fun i hi => by rw [hf i hi]; simp), zero_add] at hh
  convert hh using 1
  simp only [block, Complex.re_sum, Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,add_zero,sub_zero]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_range_add, sum_eq_zero (fun j hj => by rw [hf j hj]; simp), zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [hg,hg,show n+i+(n+j) = 2*n+i+j by omega]

theorem late_of_hankel {b : ℕ → ℂ} {a : ℝ} (h : Hankel (fun n => (b n).re) a) :
    Late a b := fun N M => ⟨M,le_rfl,shifted h N M⟩

def weight (a : ℝ) (z : ℂ) := z - a * z^2

theorem geometric (a : ℝ) (N : ℕ) (v : ℕ → ℝ) (m : ℕ) (z w : ℂ) :
    block a (fun k => w * z^(k+1)) N v m =
      w * weight a z * z^m * read N v z ^ 2 := by
  rw [block, read, pow_two,Finset.sum_mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight,pow_add]
  ring

theorem shifted_small {d : ℝ} (hd : 0 < d) {b : ℕ → ℂ}
    (h : Tendsto (fun n => (d:ℂ)^(n+1) * b n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => (d:ℂ)^n * b (n+k)) atTop (𝓝 0) := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh := (h.comp (tendsto_add_atTop_nat k)).div_const ((d:ℂ)^(k+1))
  rw [zero_div] at hh
  apply hh.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_def,pow_add]
  field_simp

theorem block_small {d : ℝ} (hd : 0 < d) {b : ℕ → ℂ}
    (h : Tendsto (fun n => (d:ℂ)^(n+1) * b n) atTop (𝓝 0)) (a : ℝ)
    (N : ℕ) (v : ℕ → ℝ) :
    Tendsto (fun n => (d:ℂ)^n * block a b N v n) atTop (𝓝 0) := by
  simp only [block,Finset.mul_sum]
  have hh (i j : ℕ) : Tendsto (fun n => (d:ℂ)^n *
      ((v i:ℂ) * (v j:ℂ) * (b (n+i+j) - a * b (n+i+j+1)))) atTop (𝓝 0) := by
    have hh := ((shifted_small hd h (i+j)).sub
      ((shifted_small hd h (i+j+1)).const_mul (a:ℂ))).const_mul ((v i:ℂ)*(v j:ℂ))
    simp only [mul_zero,sub_zero] at hh
    apply hh.congr' (.of_forall fun n => ?_)
    simp only [add_assoc]
    ring
  simpa using (tendsto_finsetSum (range N) (fun i _ =>
    tendsto_finsetSum (range N) (fun j _ => hh i j)))
end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.block_small
#print axioms FieldTarget.NewtonReview.SquareTest.late_of_hankel
