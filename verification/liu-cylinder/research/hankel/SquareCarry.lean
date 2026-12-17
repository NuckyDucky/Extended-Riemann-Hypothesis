import LiuOpeningCarry
import SquareConverse

/-! Apply the two upper bounds of LiuOpeningCarry to the actual neighboring
moments. The coefficient of the fresh mark is twice the middle entry.
The scale of the marked direction can itself be the middle entry. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.Carry
open PrimeHorn.InnerPaint.Opening
open ArtinPrimitiveRootsConjecture

def pencil (A B C : ℝ) : Form (Fin 2) (Fin 3) where
  edges := Finset.univ
  left := ![0,0,1]
  right := ![0,1,1]
  coeff := ![A,2*B,C]

def base : Fin 2 → ℝ := ![1,0]
def mark (s : ℝ) : Fin 2 → ℝ := ![0,s]

theorem pencil_eq (A B C : ℝ) (u : Fin 2 → ℝ) :
    form (pencil A B C) u = A*(u 0)^2 + 2*B*u 0*u 1 + C*(u 1)^2 := by
  norm_num [form,pencil,Fin.sum_univ_three]
  ring

theorem base_eq (A B C : ℝ) : form (pencil A B C) base = A := by
  simp [pencil_eq,base]

theorem increment (A B C s : ℝ) :
    form (pencil A B C) (base + mark s) - form (pencil A B C) (mark s) =
      A + 2*s*B := by
  simp [pencil_eq,base,mark]
  ring

theorem painted (A B C s : ℝ) :
    (jet (pencil A B C) base (mark s)).fst = A ∧
    (jet (pencil A B C) base (mark s)).snd = 2*s*B := by
  rw [(components _ _ _).1,(components _ _ _).2,base_eq]
  exact ⟨rfl,by linarith only [increment A B C s]⟩

/-- No division or choice of sign. The first cap is automatic given
the second one, even when one of the diagonal entries vanishes. -/
theorem caps_iff (A B C : ℝ) :
    (form (pencil A B C) base ≤ A + 2*A*C ∧
      form (pencil A B C) (base + mark B) - form (pencil A B C) (mark B) ≤ A + 2*A*C)
      ↔ 0 ≤ A*C - B^2 := by
  rw [base_eq,increment]
  constructor
  · intro h; linarith only [h.2]
  · intro h; constructor <;> linarith only [h,sq_nonneg B]

/-- With this paint the full family of price inequalities is exactly
the one adjacent minor. The reverse implication takes a=b=Z=1. -/
theorem prices_iff (A B C : ℝ) :
    (∀ a b Z : ℝ, 0 ≤ a → 0 ≤ b → b ≤ Z →
      a*(Z-a)*form (pencil A B C) base +
        form (pencil A B C) (a • base + b • mark B) ≤
      a*Z*(A+2*A*C) + b^2*form (pencil A B C) (mark B)) ↔ 0 ≤ A*C-B^2 := by
  constructor
  · intro h
    have hh := h 1 1 1 zero_le_one zero_le_one le_rfl
    simp only [one_smul,sub_self,mul_zero,zero_mul,zero_add,one_mul,one_pow] at hh
    linarith only [hh,increment A B C B]
  · intro h a b Z ha hb hZ
    obtain ⟨h₀,h₁⟩ := (caps_iff A B C).mpr h
    exact two_caps _ _ _ ha hb hZ h₀ h₁

def upper (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t : ℕ) :=
  let A := Q a b N p t
  let B := Q a b N p (t+1)
  let C := Q a b N p (t+2)
  form (pencil A B C) (base + mark B) - form (pencil A B C) (mark B) ≤ A+2*A*C

theorem upper_iff (a : ℝ) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (t : ℕ) :
    upper a b N p t ↔ 0 ≤ minor a b N p t := by
  simp only [upper,increment,minor]
  constructor <;> intro h <;> linarith only [h]

theorem field_iff_upper (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ ∀ (N : ℕ) (p : ℕ → ℝ), ∃ t : ℕ, upper (9/4) (atTwo K) N p t := by
  rw [field_iff_minors]
  simp only [Minors,upper_iff]

end FieldTarget.NewtonReview.SquareTest.Carry
open FieldTarget.NewtonReview.SquareTest.Carry
#print axioms painted
#print axioms caps_iff
#print axioms prices_iff
#print axioms field_iff_upper
