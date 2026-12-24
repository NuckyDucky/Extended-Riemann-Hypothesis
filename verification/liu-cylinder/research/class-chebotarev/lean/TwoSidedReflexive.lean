import Mathlib

/-!
# Two-sided tests and algebraic reflexivity

View every product's table across the diagonal split as a matrix `Z : Matrix U W K`, with
`U` indexing the pair `(a,c)` and `W` the pair `(b,d)`. A two-sided test `x ⊗ y` kills `Z`
when `x ⬝ᵥ (Z *ᵥ y) = 0`, and pairs with the target `Y` as `x ⬝ᵥ (Y *ᵥ y)`.

A subspace `V` is **algebraically reflexive** (as the operator space `x ↦ x ᵥ* Z`) when every
`Q` with `x ᵥ* Q ∈ {x ᵥ* Z : Z ∈ V}` for all `x` already lies in `V`.

`separates_of_reflexive`: if `V` is reflexive and `Y ∉ V`, some rank-one test kills `V` and
separates `Y`. Combined with Meshulam–Šemrl (Linear Algebra Appl. 383 (2004) 143–150; cited,
not formalized), exact blocking of two-sided tests while `Y ∉ V` forces a nonzero element of
`V` of rank at most `2·dim V − 2`.

Linear algebra over any field, Mathlib only.
-/

namespace ClassChebotarev.TwoSided

open Matrix

variable {K : Type*} [Field K] {U W : Type*} [Fintype U] [Fintype W] [DecidableEq W]

/-- Algebraic reflexivity of `V`, read as the operator space `x ↦ x ᵥ* Z`. -/
def Reflexive (V : Submodule K (Matrix U W K)) : Prop :=
  ∀ Q : Matrix U W K, (∀ x : U → K, ∃ Z ∈ V, x ᵥ* Q = x ᵥ* Z) → Q ∈ V

/-- A linear functional on `W → K` is a dot product with its values on the basis. -/
theorem functional_eq_dot (f : Module.Dual K (W → K)) (v : W → K) :
    f v = v ⬝ᵥ (fun j => f (fun k => if j = k then 1 else 0)) := by
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  simp [dotProduct, smul_eq_mul]

/-- **Reflexive spaces are separated by rank-one tests.** -/
theorem separates_of_reflexive (V : Submodule K (Matrix U W K)) (hV : Reflexive V)
    (Y : Matrix U W K) (hY : Y ∉ V) :
    ∃ x : U → K, ∃ y : W → K, (∀ Z ∈ V, x ⬝ᵥ (Z *ᵥ y) = 0) ∧ x ⬝ᵥ (Y *ᵥ y) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  apply hY
  apply hV
  intro x
  -- the image of `V` under `Z ↦ x ᵥ* Z`
  let φ : Matrix U W K →ₗ[K] (W → K) :=
    { toFun := fun Z => x ᵥ* Z
      map_add' := fun A B => by
        ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext j; simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  by_cases hmem : x ᵥ* Y ∈ V.map φ
  · obtain ⟨Z, hZ, e⟩ := Submodule.mem_map.mp hmem
    exact ⟨Z, hZ, e.symm⟩
  · exfalso
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
    set y : W → K := fun j => f (fun k => if j = k then 1 else 0)
    have kill : ∀ Z ∈ V, x ⬝ᵥ (Z *ᵥ y) = 0 := by
      intro Z hZ
      rw [Matrix.dotProduct_mulVec, ← functional_eq_dot]
      have : f (φ Z) ∈ (V.map φ).map f := Submodule.mem_map.mpr ⟨φ Z, ⟨Z, hZ, rfl⟩, rfl⟩
      rw [hmap] at this
      exact (Submodule.mem_bot K).mp this
    have := h x y kill
    rw [Matrix.dotProduct_mulVec, ← functional_eq_dot] at this
    exact hf this

end ClassChebotarev.TwoSided

#print axioms ClassChebotarev.TwoSided.separates_of_reflexive
