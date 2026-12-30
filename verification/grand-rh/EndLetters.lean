import Mathlib

/-!
Two endpoint letters represent the action of a nonempty quadratic cylinder
on all incoming states and continuations. A nonnegative internal cost stays
in the ledger. The inner product is real, allowing complex or vector signals.
-/
noncomputable section
open scoped InnerProductSpace
namespace GrandRH.EndLetters
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[ext] structure Block (E : Type*) where
  mass : ℝ
  left : E
  right : E
  inside : ℝ

namespace Block
def step (A : Block E) := A.left + A.right
def bill (A : Block E) (v : E) := A.inside + A.mass * ‖v + A.left‖^2
def seam (A B : Block E) := A.right + B.left
def fee (A B : Block E) := A.mass*B.mass/(A.mass+B.mass)*‖A.seam B‖^2

def join (A B : Block E) : Block E where
  mass := A.mass+B.mass
  left := A.left + (B.mass/(A.mass+B.mass)) • A.seam B
  right := B.right + (A.mass/(A.mass+B.mass)) • A.seam B
  inside := A.inside+B.inside+A.fee B

theorem split (x s : E) (m n : ℝ) (h : m+n ≠ 0) :
    m*‖x‖^2 + n*‖x+s‖^2 =
    m*n/(m+n)*‖s‖^2 + (m+n)*‖x + (n/(m+n)) • s‖^2 := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  field_simp
  ring

theorem step_join (A B : Block E) (h : A.mass+B.mass ≠ 0) :
    (A.join B).step = A.step + B.step := by
  have v : (B.mass/(A.mass+B.mass)) • A.seam B +
      (A.mass/(A.mass+B.mass)) • A.seam B = A.seam B := by
    rw [← add_smul, ← add_div, add_comm B.mass A.mass, div_self h, one_smul]
  simp only [step, join]
  calc
    _ = A.left + B.right + ((B.mass/(A.mass+B.mass)) • A.seam B +
        (A.mass/(A.mass+B.mass)) • A.seam B) := by abel
    _ = _ := by rw [v,seam]; abel

theorem bill_join (A B : Block E) (h : A.mass+B.mass ≠ 0) (v : E) :
    (A.join B).bill v = A.bill v + B.bill (v + A.step) := by
  have t : v + A.step + B.left = (v + A.left) + A.seam B := by
    unfold step seam
    abel
  simp only [bill,join,fee]
  rw [t, ← add_assoc v A.left]
  linarith only [split (v + A.left) (A.seam B) A.mass B.mass h]

omit [InnerProductSpace ℝ E] in
theorem fee_nonneg (A B : Block E) (ha : 0 < A.mass) (hb : 0 < B.mass) :
    0 ≤ A.fee B := by unfold fee; positivity

omit [InnerProductSpace ℝ E] in
theorem fee_zero (A B : Block E) (ha : 0 < A.mass) (hb : 0 < B.mass) :
    A.fee B = 0 ↔ A.right = -B.left := by
  have h : 0 < A.mass*B.mass/(A.mass+B.mass) := by positivity
  rw [fee,mul_eq_zero]
  simp [h.ne',seam,add_eq_zero_iff_eq_neg]

omit [InnerProductSpace ℝ E] in
theorem floor (A : Block E) (ha : 0 < A.mass) (v : E) :
    A.inside ≤ A.bill v := le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))

omit [InnerProductSpace ℝ E] in
theorem min_at (A : Block E) : A.bill (-A.left) = A.inside := by simp [bill]

omit [InnerProductSpace ℝ E] in
theorem unique (A B : Block E) (ha : 0 < A.mass) (hm : A.mass = B.mass)
    (hs : A.step = B.step) (h : ∀ v, A.bill v = B.bill v) : A = B := by
  have hb := ha.trans_eq hm
  have e : A.inside = B.inside := by
    apply le_antisymm
    · simpa only [h, min_at] using A.floor ha (-B.left)
    · simpa only [← h, min_at] using B.floor hb (-A.left)
  have eq := h (-A.left)
  rw [min_at,e,bill,eq_comm,add_eq_left,mul_eq_zero] at eq
  have hv := (eq.resolve_left hb.ne')
  have hu : A.left = B.left := by
    have eu := norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
    exact (neg_add_eq_zero.mp eu)
  rw [step, step, hu] at hs
  exact Block.ext hm hu (add_left_cancel hs) e

theorem assoc (A B C : Block E) (ha : 0 < A.mass) (hb : 0 < B.mass)
    (hc : 0 < C.mass) : (A.join B).join C = A.join (B.join C) := by
  have ab : 0 < (A.join B).mass := add_pos ha hb
  have bc : 0 < (B.join C).mass := add_pos hb hc
  have abc := (add_pos ab hc).ne'
  have abc' := (add_pos ha bc).ne'
  have x := (add_pos ha hb).ne'
  have y := (add_pos hb hc).ne'
  refine unique _ _ (add_pos ab hc) (add_assoc _ _ _) ?_ ?_
  · rw [step_join _ _ abc,step_join _ _ abc',step_join _ _ x,step_join _ _ y,add_assoc]
  · intro v
    rw [bill_join _ _ abc, bill_join _ _ abc', bill_join _ _ x, bill_join _ _ y,
      step_join _ _ x, add_assoc v, add_assoc]

/-- Each input piece can be treated as two boundary impulses and a constant. -/
theorem add_internal (A B : Block E) :
    (A.join B).inside = A.inside + B.inside + A.fee B := rfl

omit [InnerProductSpace ℝ E] in
theorem fixed_endpoints (A B : Block E) (h₁ : A.mass = B.mass)
    (h₂ : A.left = B.left) (h₃ : A.right = B.right) (v : E) :
    A.step = B.step ∧ A.bill v - B.bill v = A.inside - B.inside := by
  simp [step,bill,h₁,h₂,h₃]

/-- A leaf is one interval whose jump occurs at its left boundary. -/
def leaf (m : ℝ) (x : E) : Block E := ⟨m,x,0,0⟩

omit [InnerProductSpace ℝ E] in
theorem leaf_law (m : ℝ) (x v : E) :
    (leaf m x).step = x ∧ (leaf m x).bill v = m*‖v+x‖^2 := by simp [leaf,step,bill]

end Block
open Block

/-- A binary dictionary. A leaf bills one segment, possibly a prior summary. -/
inductive Tree (E : Type*) where
  | tip (p : Block E) (hm : 0 < p.mass)
  | node (l r : Tree E)

namespace Tree
def reduce : Tree E → Block E
  | tip p _ => p
  | node a b => a.reduce.join b.reduce

theorem mass (t : Tree E) : 0 < t.reduce.mass := by
  induction t with
  | tip p hm => exact hm
  | node a b ha hb => exact add_pos ha hb

def total : Tree E → E
  | tip p _ => p.step
  | node a b => a.total + b.total

def direct : Tree E → E → ℝ
  | tip p _, v => p.bill v
  | node a b, v => a.direct v + b.direct (v+a.total)

theorem run (t : Tree E) : t.reduce.step = t.total := by
  induction t with
  | tip p hm => rfl
  | node a b ha hb =>
    rw [reduce, total, step_join _ _ (add_pos a.mass b.mass).ne', ha,hb]

theorem price (t : Tree E) (v : E) : t.reduce.bill v = t.direct v := by
  induction t generalizing v with
  | tip p hm => rfl
  | node a b ha hb =>
    rw [reduce,direct,bill_join _ _ (add_pos a.mass b.mass).ne',ha,hb,a.run]

def accrued : Tree E → ℝ
  | tip p _ => p.inside
  | node a b => a.accrued + b.accrued + a.reduce.fee b.reduce

theorem internal (t : Tree E) : t.reduce.inside = t.accrued := by
  induction t with
  | tip p hm => rfl
  | node a b ha hb => rw [reduce,accrued,add_internal,ha,hb]

theorem exact_cost (t : Tree E) (v : E) :
    t.direct v = t.accrued + t.reduce.mass * ‖v + t.reduce.left‖^2 := by
  rw [← t.price,bill,t.internal]

theorem best (t : Tree E) :
    (∀ v, t.accrued ≤ t.direct v) ∧ t.direct (-t.reduce.left) = t.accrued := by
  simp only [← t.price,← t.internal]
  exact ⟨t.reduce.floor t.mass,t.reduce.min_at⟩

end Tree

/-- Geometric cost bound from the two displayed energy inequalities. -/
theorem cheap_word {δ k q t : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hk : 0 < k)
    (hq : q ≤ k^2 * ((1+δ)^2-1+δ^2))
    (ht : k*(1-δ)^2/(1+δ)^2 ≤ t) :
    q ≤ (2*k*δ*(1+δ)^3/(1-δ)^2) * t := by
  have hh : 0 < 1-δ := by linarith
  calc
    q ≤ _ := hq
    _ = (2*k*δ*(1+δ)^3/(1-δ)^2) * (k*(1-δ)^2/(1+δ)^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

#print axioms Block.split
#print axioms Block.step_join
#print axioms Block.bill_join
#print axioms Block.fee_nonneg
#print axioms Block.fee_zero
#print axioms Block.floor
#print axioms Block.min_at
#print axioms Block.unique
#print axioms Block.assoc
#print axioms Block.add_internal
#print axioms Block.fixed_endpoints
#print axioms Block.leaf_law
#print axioms Tree.mass
#print axioms Tree.run
#print axioms Tree.price
#print axioms Tree.internal
#print axioms Tree.exact_cost
#print axioms Tree.best
#print axioms cheap_word
end GrandRH.EndLetters
