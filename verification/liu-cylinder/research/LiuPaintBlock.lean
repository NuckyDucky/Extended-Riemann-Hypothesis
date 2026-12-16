import LiuTriangles
import LiuOpeningPhase

/-! Liu §31 and §40, applied to the actual integral quaternion marks.
The action permutes the three labelled marks. The table represents 3 H.
The labels in the two cosets are r^i and τ r^i, in that order. -/
noncomputable section
namespace FieldTarget.PaintBlock
open PrimeHorn.InnerPaint CylinderWeilTrace Matrix

abbrev S := Equiv.Perm (Fin 3)
abbrev M := Matrix (Fin 3) (Fin 3) ℤ

def raw (g : S) : Quaternion ℤ :=
  -(marks (g 0) * star (marks 0) + marks (g 1) * star (marks 1) +
    marks (g 2) * star (marks 2))

def rot : S := Equiv.swap 0 1 * Equiv.swap 1 2
def slot (a : Bool) (i : Fin 3) : S :=
  (if a then Equiv.swap 1 2 else 1) * rot ^ i.val

theorem enumeration : Function.Bijective (fun p : Bool × Fin 3 => slot p.1 p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have h : ∀ p q : Bool × Fin 3, slot p.1 p.2 = slot q.1 q.2 → p = q := by decide +kernel
    exact fun {p q} he => h p q he
  · rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]; decide

def T : M := !![-2,1,1; 1,-2,1; 1,1,-2]
def D : M := !![0,1,-1; -1,0,1; 1,-1,0]

theorem neg_gram : ∀ i j, T i j = -(marks i * star (marks j)).re := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem trace : ∀ g : S, (raw g).re = -3 * s3StandardTrace g := by decide +kernel

theorem blocks : ∀ (a b : Bool) (i j : Fin 3),
    let q := raw ((slot a i)⁻¹ * slot b j)
    q.re = (if a = b then 3 * T i j else 0) ∧
    q.imI = (if a = b then 3 * D i j else 0) ∧ q.imJ = q.imI ∧ q.imK = -q.imI := by
  decide +kernel

theorem liu (a b : Bool) (i j : Fin 3) :
    -s3StandardTrace ((slot a i)⁻¹ * slot b j) = if a = b then T i j else 0 := by
  have h := (blocks a b i j).1
  rw [trace] at h
  split at h <;> simp_all
  omega

theorem skew : Dᵀ = -D := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem square : D * D = T := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dual_square : Dᵀ * D = -T := by rw [skew, neg_mul, square]

theorem reversal : ∀ g h : S,
    (raw (h * g * h⁻¹)).imJ = (Equiv.Perm.sign h : ℤ) * (raw g).imJ := by decide +kernel

theorem kernel_trace (a b : Bool) (i j : Fin 3) :
    s3StandardTrace (slot b j * (slot a i)⁻¹) =
      -(if a = b then T i j else 0) := by
  have swap : ∀ g h : S, s3StandardTrace (g * h) = s3StandardTrace (h * g) := by
    decide +kernel
  rw [swap,← liu,neg_neg]

/-- The sign convention for every power in the local Euler logarithm. -/
theorem euler (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
    (x : ℂ) (j : ℕ) :
    ((raw ((discriminant23GaloisPermutation g)^j)).re : ℂ) * x^j / (j:ℂ) =
      -3 * discriminant23EulerLogTerm g x j := by
  rw [trace,discriminant23EulerLogTerm,discriminant23StandardTrace,map_pow]
  push_cast
  ring

/-- Residue one selects eight times the original signed block. -/
theorem lift24 (a b : Bool) (i j : Fin 3) (u v : (ZMod 12)ˣ) :
    LiuTriangles.K (slot a i,u) (slot b j,v) =
      if a = b ∧ u = v then 8 * (T i j : ℝ) else 0 := by
  simp only [LiuTriangles.K,Matrix.of_apply,powerMark,pow_one,Units.val_eq_one,inv_mul_eq_one]
  have h := liu a b i j
  by_cases hu : u = v
  · by_cases ha : a = b
    · rw [ite_eq_left hu,ite_eq_left ⟨ha,hu⟩,← (h.trans (ite_eq_left ha))]
      push_cast
      ring
    · have he := h.trans (ite_eq_right ha)
      simp [hu,ha, neg_eq_zero.mp he]
  · simp [hu]

end FieldTarget.PaintBlock
end
#print axioms FieldTarget.PaintBlock.blocks
#print axioms FieldTarget.PaintBlock.dual_square
#print axioms FieldTarget.PaintBlock.euler
#print axioms FieldTarget.PaintBlock.lift24
