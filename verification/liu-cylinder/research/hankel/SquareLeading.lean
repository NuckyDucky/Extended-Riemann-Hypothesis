import LiuMoments

/-! For the user's nested Hankel matrices, positivity of the determinant
in every dimension is equivalent to positive definiteness in every
dimension. Use one adjugate column to separate the last coordinate. -/
noncomputable section
namespace FieldTarget.LiuMoments
open Matrix Finset

private theorem last_zero {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hA : (A.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (x : Fin (n+1) → ℝ) (h : x (Fin.last n) = 0) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  let y := fun i : Fin n => x i.castSucc
  have hy : y ≠ 0 := by
    intro hz
    apply hx
    funext i
    refine Fin.lastCases h (fun j => ?_) i
    exact congrFun hz j
  have he : x ⬝ᵥ (A *ᵥ x) =
      y ⬝ᵥ (A.submatrix Fin.castSucc Fin.castSucc *ᵥ y) := by
    simp only [dotProduct,mulVec,submatrix_apply,y,Fin.sum_univ_castSucc,h,
      mul_zero,zero_mul,add_zero]
  rw [he]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hy

theorem extend_last {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hs : A.IsSymm) (hA : (A.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (hd : 0 < A.det) : A.PosDef := by
  let k := Fin.last n
  let v := A.adjugate.col k
  have hv : 0 < v k := by
    simpa [v,k,adjugate_fin_succ_eq_det_submatrix,← two_mul, pow_mul] using hA.det_pos
  have hAv : A *ᵥ v = fun i => if i = k then A.det else 0 := by
    ext i
    simp [v,← col_mul_eq_mulVec_col,mul_adjugate,Matrix.one_apply]
  have prod (x : Fin (n+1) → ℝ) : x ⬝ᵥ (A *ᵥ v) = x k * A.det := by
    simp [hAv,dotProduct]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs) ?_
  intro x hx
  rw [star_trivial]
  by_cases h : x k = 0
  · exact last_zero hA x h hx
  let t := x k / v k
  let y := x - t • v
  have hy : y (Fin.last n) = 0 := by
    change x k - t * v k = 0
    rw [show t * v k = x k from div_mul_cancel₀ _ hv.ne',sub_self]
  have hq : 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    by_cases he : y = 0
    · simp [he]
    · exact (last_zero hA y hy he).le
  have he : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ x) - t^2 * v k * A.det := by
    rw [show y = x - t • v from rfl,mulVec_sub,mulVec_smul,sub_dotProduct,
      dotProduct_sub,smul_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      hs.dotProduct_mulVec_comm (x:=v) (y:=x),prod,prod]
    simp only [smul_eq_mul]
    have ht : x k = t*v k := (div_mul_cancel₀ _ hv.ne').symm
    rw [ht]
    ring
  have ht : t ≠ 0 := div_ne_zero h hv.ne'
  have hp := mul_pos (mul_pos (sq_pos_of_ne_zero ht) hv) hd
  linarith only [he,hp,hq]

theorem H_positive (z : ℕ → ℝ) :
    (∀ n : ℕ, 0 < (H z n).det) ↔ ∀ n : ℕ, (H z n).PosDef := by
  constructor
  · intro h n
    induction n with
    | zero =>
      refine PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => (hx (Subsingleton.elim _ _)).elim)
      exact isHermitian_iff_isSymm.mpr (by ext i j; exact Fin.elim0 i)
    | succ n ih =>
      apply extend_last _ _ (h (n+1))
      · ext i j
        simp [H,add_comm]
      · exact ih
  · exact fun h n => (h n).det_pos

end FieldTarget.LiuMoments
end
#print axioms FieldTarget.LiuMoments.H_positive
