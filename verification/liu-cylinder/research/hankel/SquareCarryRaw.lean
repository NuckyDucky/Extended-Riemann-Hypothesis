import SquareCarry

/-! Paint the coefficient vectors before doing either summation.
The form contains the individual differences of the arithmetic
coefficients only. No moment or determinant enters its definition. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.Carry
open PrimeHorn.InnerPaint.Opening Finset

def coeffForm (a : ℝ) (b : ℕ → ℂ) (N t : ℕ) :
    Form (ℕ × Fin 2) ((ℕ × ℕ) × (Fin 2 × Fin 2)) where
  edges := (range N ×ˢ range N) ×ˢ (univ ×ˢ univ)
  left := fun e => (e.1.1,e.2.1)
  right := fun e => (e.1.2,e.2.2)
  coeff := fun e =>
    let n := t + (e.2.1.val + e.2.2.val) + e.1.1 + e.1.2
    (b n).re - a*(b (n+1)).re

def ink (p : ℕ → ℝ) (u : Fin 2 → ℝ) (i : ℕ × Fin 2) := p i.1 * u i.2

theorem ink_add (p : ℕ → ℝ) (u v : Fin 2 → ℝ) :
    ink p (u + v) = ink p u + ink p v := by
  funext i; simp [ink,mul_add]

variable (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t : ℕ)

theorem compress (u : Fin 2 → ℝ) :
    form (coeffForm a b N t) (ink p u) =
      form (pencil (Q a b N p t) (Q a b N p (t+1)) (Q a b N p (t+2))) u := by
  rw [pencil_eq]
  simp only [form,coeffForm,sum_product,Q_real,ink,Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, zero_add, Nat.reduceAdd,
    sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem raw_jet (s : ℝ) :
    let H := coeffForm a b N t
    let J := jet H (ink p base) (ink p (mark s))
    J.fst = Q a b N p t ∧ J.snd = 2*s*Q a b N p (t+1) ∧
      form H (ink p (mark s)) = s^2*Q a b N p (t+2) := by
  dsimp only
  rw [(components _ _ _).1,(components _ _ _).2,← ink_add,compress,compress,compress]
  norm_num [pencil_eq,base,mark]
  constructor <;> ring

theorem raw_cap_iff :
    let H := coeffForm a b N t
    let u := ink p base
    let v := ink p (mark 1)
    let J := jet H u v
    (J.snd)^2 ≤ 4 * J.fst * form H v ↔ 0 ≤ minor a b N p t := by
  dsimp only
  obtain ⟨hx,hy,hz⟩ := raw_jet a b N p t 1
  rw [hx,hy,hz,minor]
  constructor <;> intro h <;> linarith only [h]

end FieldTarget.NewtonReview.SquareTest.Carry
open FieldTarget.NewtonReview.SquareTest.Carry
#print axioms compress
#print axioms raw_jet
#print axioms raw_cap_iff
