import LiuTriangles

/-! Compare the two translated kernels in the common −8 normalization.
The trace difference of the conductor comparison uses +4 instead. -/
noncomputable section
namespace FieldTarget.LiuOpposite
open LiuTriangles Matrix CylinderWeilTrace
open private rank_trace from LiuTriangles

def flip (g : G) : G := (g.1,-g.2)
def B : End24 := Matrix.of (fun g h => K (flip g) h)

theorem twice (g : G) : flip (flip g) = g := by simp [flip]

theorem residue (g h : G) :
    B g h = if (↑(g.2⁻¹ * h.2) : ZMod 12) = 11 then
       (-8:ℝ) * (s3StandardTrace (g.1⁻¹ * h.1) : ℝ) else 0 := by
  have he : (11:ZMod 12) = -1 := by decide +kernel
  have iffneg (a : ZMod 12) : -a = 1 ↔ a = 11 := by rw [he,neg_eq_iff_eq_neg]
  simp only [B,Matrix.of_apply,flip,K,powerMark,pow_one,inv_neg,neg_mul,Units.val_neg,iffneg]
  split <;> norm_num

theorem move (g h : G) : K (flip g) h = K g (flip h) := by
  simp [flip,K,inv_neg]

theorem symmetric_K : Kᵀ = K := by rw [relative,transpose_smul,LiuTriangles.symmetric]

theorem symmetric_B : Bᵀ = B := by
  ext g h
  change K (flip h) g = K (flip g) h
  rw [move h g]
  exact congrArg (fun M : End24 => M (flip g) h) symmetric_K

theorem left (A : End24) (g h : G) : (B * A) g h = (K * A) (flip g) h := by
  simp only [Matrix.mul_apply,B,Matrix.of_apply]

theorem right (A : End24) (g h : G) : (A * B) g h = (A * K) g (flip h) := by
  simp only [Matrix.mul_apply,B,Matrix.of_apply,move]

theorem product : K * B = (-24:ℝ) • B ∧ B * K = (-24:ℝ) • B := by
  constructor
  · ext g h
    rw [right,LiuTriangles.square]
    simp only [Matrix.smul_apply,B,Matrix.of_apply,move]
  · ext g h
    rw [left,LiuTriangles.square]
    rfl

theorem squares : B * B = K * K := by
  ext g h
  rw [left,product.1,LiuTriangles.square]
  simp only [B,Matrix.of_apply,twice,Matrix.smul_apply]

theorem gram : Bᵀ * B = Kᵀ * K := by rw [symmetric_B,symmetric_K,squares]

theorem trace_B : B.trace = 0 := by
  have h : (1 : ZMod 12) ≠ 11 := by decide +kernel
  simp [Matrix.trace,Matrix.diag_apply,residue,h]

theorem trace_K : K.trace = -384 := by
  rw [relative,trace_smul,← rank_trace proj proj_sq,proj_rank]
  norm_num

def plus : End24 := (-1/48:ℝ) • (K+B)
def minus : End24 := (-1/48:ℝ) • (K-B)

theorem symmetric : plusᵀ = plus ∧ minusᵀ = minus := by
  simp [plus,minus,transpose_smul,symmetric_B,symmetric_K]

theorem split : plus + minus = proj := by
  rw [plus,minus,relative]
  module

theorem projections :
    plus * plus = plus ∧ minus * minus = minus ∧ plus * minus = 0 ∧ minus * plus = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [plus,minus,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,
      sub_mul,mul_sub,product.1,product.2,squares,LiuTriangles.square] <;> module

theorem ranks : plus.rank = 8 ∧ minus.rank = 8 := by
  have hp : plus.trace = 8 := by rw [plus,trace_smul,trace_add,trace_K,trace_B]; norm_num
  have hm : minus.trace = 8 := by rw [minus,trace_smul,trace_sub,trace_K,trace_B]; norm_num
  exact ⟨by exact_mod_cast (rank_trace plus projections.1).trans hp,
    by exact_mod_cast (rank_trace minus projections.2.1).trans hm⟩

theorem acts : B * plus = (-24:ℝ) • plus ∧ B * minus = (24:ℝ) • minus := by
  constructor <;>
    simp only [plus,minus,Matrix.mul_smul,mul_add,mul_sub,product.2,squares,LiuTriangles.square] <;>
    module

theorem rank_B : B.rank = 16 := by
  have hs : (B * B).rank = 16 := by
    rw [squares,LiuTriangles.square,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)),rank_K]
  refine le_antisymm ?_ (hs ▸ Matrix.rank_mul_le_left B B)
  have h := Matrix.rank_mul_le_left K B
  rw [product.1,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)),rank_K] at h
  exact h

end FieldTarget.LiuOpposite
#print axioms FieldTarget.LiuOpposite.residue
#print axioms FieldTarget.LiuOpposite.gram
#print axioms FieldTarget.LiuOpposite.projections
#print axioms FieldTarget.LiuOpposite.ranks
#print axioms FieldTarget.LiuOpposite.acts
#print axioms FieldTarget.LiuOpposite.rank_B
