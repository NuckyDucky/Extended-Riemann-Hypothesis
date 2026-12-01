import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A product of two copies of a normalized theta section pulled back
by an integral shear has its transported period law and determinant. -/

namespace SuperZetaResearch.LiuComparison

section Shear

variable {V : Type*} [AddCommGroup V]

/-- The two blocks retain their order under the triangular change. -/
def thetaShear (J : V →+ V) : V × V ≃+ V × V where
  toFun z := (z.1 + J z.2, z.2)
  invFun z := (z.1 - J z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' := by
    intro x y
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

theorem thetaShear_preserves_lattice (J : V →+ V) (Λ : AddSubgroup V)
    (hJ : ∀ x ∈ Λ, J x ∈ Λ) (z : V × V) :
    (thetaShear J z).1 ∈ Λ ∧ (thetaShear J z).2 ∈ Λ ↔ z.1 ∈ Λ ∧ z.2 ∈ Λ := by
  change z.1 + J z.2 ∈ Λ ∧ z.2 ∈ Λ ↔ z.1 ∈ Λ ∧ z.2 ∈ Λ
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa only [add_sub_cancel_right] using Λ.sub_mem h₁ (hJ z.2 h₂), h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Λ.add_mem h₁ (hJ z.2 h₂), h₂⟩

theorem thetaShear_det {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι R) :
    (Matrix.fromBlocks 1 J 0 (1 : Matrix ι ι R)).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end Shear

section Section

variable {V : Type*}

/-- The constant coordinate has weight three, and each cubic
eigenline has the original base form. -/
noncomputable def cubicThetaFromBase (F : V → ℂ) (z : V × V × V) : ℂ :=
  F z.1 ^ 3 * F z.2.1 * F z.2.2

noncomputable def cubicThetaBaseForm (H : V → V → ℂ) (x y : V × V × V) : ℂ :=
  3 * H x.1 y.1 + H x.2.1 y.2.1 + H x.2.2 y.2.2

theorem cubicThetaFromBase_normalized [Zero V] {F : V → ℂ} (hF : F 0 = 1) :
    cubicThetaFromBase F 0 = 1 := by
  simp [cubicThetaFromBase, hF]

theorem cubicThetaFromBase_differentiable [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : V → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (cubicThetaFromBase F) := by
  have h₀ : Differentiable ℂ (fun z : V × V × V ↦ F z.1) := hF.comp differentiable_fst
  have h₁ : Differentiable ℂ (fun z : V × V × V ↦ F z.2.1) :=
    hF.comp (differentiable_fst.comp differentiable_snd)
  have h₂ : Differentiable ℂ (fun z : V × V × V ↦ F z.2.2) :=
    hF.comp (differentiable_snd.comp differentiable_snd)
  exact ((h₀.pow 3).mul h₁).mul h₂

theorem cubicThetaFromBase_swap (F : V → ℂ) (z : V × V × V) :
    cubicThetaFromBase F (z.1, z.2.2, z.2.1) = cubicThetaFromBase F z := by
  unfold cubicThetaFromBase
  ring

theorem cubicThetaFromBase_period [AddCommGroup V] (Λ : AddSubgroup V) (F : V → ℂ)
    (H : V → V → ℂ) (χ : V → ℂ)
    (hF : ∀ l ∈ Λ, ∀ z, F (z + l) =
      χ l * Complex.exp (H l z + H l l / 2) * F z)
    (z l : V × V × V) (h0 : l.1 ∈ Λ) (h1 : l.2.1 ∈ Λ) (h2 : l.2.2 ∈ Λ) :
    cubicThetaFromBase F (z + l) = (χ l.1 ^ 3 * χ l.2.1 * χ l.2.2) *
      Complex.exp (cubicThetaBaseForm H l z + cubicThetaBaseForm H l l / 2) *
      cubicThetaFromBase F z := by
  simp only [cubicThetaFromBase, cubicThetaBaseForm, Prod.fst_add, Prod.snd_add]
  rw [hF _ h0, hF _ h1, hF _ h2]
  have h : 3 * H l.1 z.1 + H l.2.1 z.2.1 + H l.2.2 z.2.2 +
        (3 * H l.1 l.1 + H l.2.1 l.2.1 + H l.2.2 l.2.2) / 2 =
      (3 : ℕ) * (H l.1 z.1 + H l.1 l.1 / 2) +
        (H l.2.1 z.2.1 + H l.2.1 l.2.1 / 2) +
        (H l.2.2 z.2.2 + H l.2.2 l.2.2 / 2) := by
    push_cast
    ring
  rw [h]
  simp only [Complex.exp_add, Complex.exp_nat_mul]
  ring

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Pull the tensor product of the original sections back by the shear. -/
noncomputable def shearedTheta (J : V →L[ℂ] V) (F : V → ℂ) (z : V × V) : ℂ :=
  F (z.1 + J z.2) * F z.2

noncomputable def shearedThetaForm (J : V →L[ℂ] V) (H : V → V → ℂ)
    (x y : V × V) : ℂ :=
  H (x.1 + J x.2) (y.1 + J y.2) + H x.2 y.2

theorem shearedTheta_normalized (J : V →L[ℂ] V) {F : V → ℂ} (hF : F 0 = 1) :
    shearedTheta J F 0 = 1 := by
  simp [shearedTheta, hF]

/-- The original section and the shear have identical pure-variable
restrictions when the section is invariant under the phase swap. -/
theorem shearedTheta_axes (J : V →L[ℂ] V) {F : V → ℂ}
    (hF : F 0 = 1) (hSwap : ∀ y, F (J y) = F y) (x y : V) :
    shearedTheta J F (x, 0) = F x ∧ shearedTheta J F (0, y) = F y ^ 2 := by
  simp [shearedTheta, hF, hSwap, pow_two]

theorem shearedTheta_differentiable (J : V →L[ℂ] V) {F : V → ℂ}
    (hF : Differentiable ℂ F) : Differentiable ℂ (shearedTheta J F) := by
  exact (hF.comp (differentiable_fst.add (J.differentiable.comp differentiable_snd))).mul
    (hF.comp differentiable_snd)

theorem shearedThetaForm_positive (J : V →L[ℂ] V) (H : V → V → ℂ)
    (h0 : H 0 0 = 0) (hH : ∀ x ≠ 0, 0 < (H x x).re)
    {z : V × V} (hz : z ≠ 0) : 0 < (shearedThetaForm J H z z).re := by
  have hn (x : V) : 0 ≤ (H x x).re := by
    by_cases h : x = 0
    · simp [h, h0]
    · exact (hH x h).le
  rw [shearedThetaForm, Complex.add_re]
  by_cases h₂ : z.2 = 0
  · have h₁ : z.1 ≠ 0 := fun h ↦ hz (Prod.ext h h₂)
    simpa only [h₂, map_zero, add_zero, h0, Complex.zero_re] using hH z.1 h₁
  · exact add_pos_of_nonneg_of_pos (hn _) (hH z.2 h₂)

/-- The period multiplier is the pullback of the product multiplier on
the two copies of the original lattice. -/
theorem shearedTheta_period (J : V →L[ℂ] V) (Λ : AddSubgroup V) (F : V → ℂ)
    (H : V → V → ℂ) (χ : V → ℂ) (hJ : ∀ x ∈ Λ, J x ∈ Λ)
    (hF : ∀ l ∈ Λ, ∀ z, F (z + l) =
      χ l * Complex.exp (H l z + H l l / 2) * F z)
    (z l : V × V) (h₁ : l.1 ∈ Λ) (h₂ : l.2 ∈ Λ) :
    shearedTheta J F (z + l) = (χ (l.1 + J l.2) * χ l.2) *
      Complex.exp (shearedThetaForm J H l z + shearedThetaForm J H l l / 2) *
      shearedTheta J F z := by
  unfold shearedTheta shearedThetaForm
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  have h : z.1 + l.1 + (J z.2 + J l.2) = (z.1 + J z.2) + (l.1 + J l.2) := by abel
  rw [h, hF _ (Λ.add_mem h₁ (hJ l.2 h₂)), hF _ h₂]
  rw [show H (l.1 + J l.2) (z.1 + J z.2) + H l.2 z.2 +
      (H (l.1 + J l.2) (l.1 + J l.2) + H l.2 l.2) / 2 =
      (H (l.1 + J l.2) (z.1 + J z.2) + H (l.1 + J l.2) (l.1 + J l.2) / 2) +
      (H l.2 z.2 + H l.2 l.2 / 2) by ring]
  simp only [Complex.exp_add]
  ring

end Section

#print axioms thetaShear_preserves_lattice
#print axioms thetaShear_det
#print axioms cubicThetaFromBase_normalized
#print axioms cubicThetaFromBase_differentiable
#print axioms cubicThetaFromBase_swap
#print axioms cubicThetaFromBase_period
#print axioms shearedTheta_normalized
#print axioms shearedTheta_axes
#print axioms shearedTheta_differentiable
#print axioms shearedThetaForm_positive
#print axioms shearedTheta_period

end SuperZetaResearch.LiuComparison
