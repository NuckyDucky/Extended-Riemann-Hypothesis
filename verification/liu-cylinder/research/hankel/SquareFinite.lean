import SquareShift
/-! Separate the finitely many zeros through a chosen distance.
No representation as a sum over all zeros is required. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric Set
variable {a d : ℝ} {F : ℂ → ℂ} {b : ℕ → ℂ}

def node (a : ℝ) (y : ℂ) := ((a:ℂ) - y)⁻¹
def terms (a : ℝ) (s : Finset ℂ) (w : ℂ → ℕ) (k : ℕ) :=
  ∑ x ∈ s, (w x:ℂ) * node a x ^ (k+1)

theorem finite_part (hF : Differentiable ℂ F) (h0 : F a ≠ 0) (hd : 0 < d)
    (hs : LocalSeries F a (fun n => -b n)) :
    ∃ (s : Finset ℂ) (w : ℂ → ℕ), (∀ x, x ∈ s ↔ x ∈ closedBall (a:ℂ) d ∧ F x = 0) ∧
      (∀ x ∈ s, 0 < w x) ∧
      Tendsto (fun n => (d:ℂ)^(n+1) * (b n - terms a s w n)) atTop (𝓝 0) := by
  classical
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hcod : F ⁻¹' ({0}ᶜ : Set ℂ) ∈ codiscreteWithin (closedBall (a:ℂ) d) :=
    codiscreteWithin_mono (subset_univ _) (ha.preimage_zero_mem_codiscrete h0)
  have hf := (isCompact_closedBall (a:ℂ) d).finite_sdiff_of_mem_codiscreteWithin hcod
  have hh (x : ℂ) : x ∈ hf.toFinset ↔ x ∈ closedBall (a:ℂ) d ∧ F x = 0 := by simp
  obtain ⟨w,hw,ht⟩ := shell _ hF h0 hd hh hs
  refine ⟨_,w,hh,hw,?_⟩
  have hn := ht.neg
  rw [neg_zero] at hn
  apply hn.congr' (.of_forall fun n => ?_)
  simp only [terms,node,mul_sub,Finset.mul_sum,div_eq_mul_inv,mul_pow,neg_add_rev,
    mul_neg, neg_neg]
  have he : (∑ x ∈ hf.toFinset, (w x:ℂ) *
      ((d:ℂ)^(n+1) * ((a:ℂ)-x)⁻¹^(n+1))) =
      ∑ x ∈ hf.toFinset, (d:ℂ)^(n+1) * ((w x:ℂ) * ((a:ℂ)-x)⁻¹^(n+1)) :=
    sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem block_sub (a : ℝ) (b c : ℕ → ℂ) (N : ℕ) (v : ℕ → ℝ) (m : ℕ) :
    block a (fun n => b n - c n) N v m = block a b N v m - block a c N v m := by
  simp only [block,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem block_sum (a : ℝ) (s : Finset ℂ) (w : ℂ → ℕ) (N : ℕ) (v : ℕ → ℝ) (m : ℕ) :
    block a (terms a s w) N v m =
    ∑ x ∈ s, (w x:ℂ) * weight a (node a x) * (node a x)^m * read N v (node a x)^2 := by
  simp_rw [← geometric]
  simp only [block,terms,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s:=s)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem row_error (hd : 0 < d) {s : Finset ℂ} {w : ℂ → ℕ}
    (h : Tendsto (fun n => (d:ℂ)^(n+1) * (b n - terms a s w n)) atTop (𝓝 0))
    (N : ℕ) (v : ℕ → ℝ) :
    Tendsto (fun m => (d:ℂ)^m * block a b N v m -
      ∑ x ∈ s, (w x:ℂ) * weight a (node a x) * ((d:ℂ) * node a x)^m *
      read N v (node a x)^2) atTop (𝓝 0) := by
  have ht := block_small (b:=fun n => b n - terms a s w n) hd h a N v
  apply ht.congr' (.of_forall fun m => ?_)
  rw [block_sub,block_sum,mul_sub,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow]
  ring
end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.finite_part
#print axioms FieldTarget.NewtonReview.SquareTest.row_error
