import SquareEuler
/-! The three polynomials can be chosen directly as the three outputs
of Liu's translated standard character on a nonnegative input in one coset. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open NumberField ArtinPrimitiveRootsConjecture
def once (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p q : ℕ → ℝ), ∃ m : ℕ,
    0 ≤ (block a b N p m).re ∧ 0 ≤ (block a b N q m).re ∧
    0 ≤ (block a b N (p+q) m).re

def pad (n : ℕ) (v : ℕ → ℝ) (i : ℕ) := if i < n then 0 else v (i-n)

theorem padded (a : ℝ) (b : ℕ → ℂ) (n N m : ℕ) (v : ℕ → ℝ) :
    block a b (n+N) (pad n v) m = block a b N v (m+2*n) := by
  have hf (i : ℕ) (hi : i ∈ range n) : pad n v i = 0 := ite_eq_left (mem_range.mp hi)
  have hg (i : ℕ) : pad n v (n+i) = v i := by simp [pad]
  unfold block
  rw [sum_range_add, sum_eq_zero (fun i hi => by rw [hf i hi]; simp), zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_add, sum_eq_zero (fun j hj => by rw [hf j hj]; simp), zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [hg,hg,show m+(n+i)+(n+j)=m+2*n+i+j by omega]

theorem once_iff (a : ℝ) (b : ℕ → ℂ) : once a b ↔ Triangles a b := by
  constructor
  · intro h N p q M
    obtain ⟨m,h1,h2,h3⟩ := h (M+N) (pad M p) (pad M q)
    have he : pad M p + pad M q = pad M (p+q) := by
      funext i
      simp only [Pi.add_apply,pad]
      split <;> simp
    rw [he] at h3
    rw [padded] at h1 h2 h3
    exact ⟨m+2*M,by omega,h1,h2,h3⟩
  · intro h N p q
    obtain ⟨m,_,hv⟩ := h N p q 0
    exact ⟨m,hv⟩

theorem neg_block (a : ℝ) (b : ℕ → ℂ) (N m : ℕ) (p : ℕ → ℝ) :
    block a b N (-p) m = block a b N p m := by simp [block]

/-- One shared shift for the three translated rows in the even coset. -/
def Moves (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (x : ℕ → Bool → PaintBlock.Row), (∀ n t i, 0 ≤ x n t i) →
    ∃ m : ℕ, ∀ i : Fin 3,
      0 ≤ (block a b N (fun n => PaintBlock.translated (x n) false i) m).re

def put (p q : ℕ → ℝ) (n : ℕ) (_t : Bool) : PaintBlock.Row :=
  let d := |p n| + |q n|
  ![d + p n/3, d + q n/3, d - (p n+q n)/3]

theorem put_pos (p q : ℕ → ℝ) (n : ℕ) (t : Bool) (i : Fin 3) :
    0 ≤ put p q n t i := by
  fin_cases i <;> norm_num [put] <;>
    linarith [neg_le_abs (p n),neg_le_abs (q n),le_abs_self (p n),le_abs_self (q n)]

theorem put_result (p q : ℕ → ℝ) (i : Fin 3) :
    (fun n => PaintBlock.translated (put p q n) false i) =
    (![p,q,-(p+q)] : Fin 3 → ℕ → ℝ) i := by
  funext n
  rw [PaintBlock.translated_eq]
  fin_cases i <;> norm_num [PaintBlock.act,PaintBlock.T,put,Fin.sum_univ_three] <;> ring

theorem balanced (x : ℕ → Bool → PaintBlock.Row) :
    (fun n => PaintBlock.translated (x n) false 2) =
    -((fun n => PaintBlock.translated (x n) false 0) +
      (fun n => PaintBlock.translated (x n) false 1)) := by
  funext n
  norm_num [PaintBlock.translated_eq,PaintBlock.act,PaintBlock.T,Fin.sum_univ_three]
  ring

theorem moves_iff (a : ℝ) (b : ℕ → ℂ) : Moves a b ↔ Triangles a b := by
  rw [← once_iff]
  constructor
  · intro h N p q
    obtain ⟨m,hm⟩ := h N (put p q) (put_pos p q)
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    rw [put_result] at h0 h1 h2
    change 0 ≤ (block a b N (-(p+q)) m).re at h2
    rw [neg_block] at h2
    exact ⟨m,h0,h1,h2⟩
  · intro h N x _
    obtain ⟨m,h0,h1,h2⟩ := h N (fun n => PaintBlock.translated (x n) false 0)
      (fun n => PaintBlock.translated (x n) false 1)
    refine ⟨m,fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · change 0 ≤ (block a b N (fun n => PaintBlock.translated (x n) false 2) m).re
      rw [balanced,neg_block]
      exact h2

theorem statement_of_moves
    (h : ∀ (K : Type) [Field K] [NumberField K], Moves (9/4) (atTwo K)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  statement_two fun K _ _ => (moves_iff _ _).mp (h K)

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.moves_iff
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_moves
