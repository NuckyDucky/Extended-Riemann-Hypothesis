import SquareSingle

/-! Exact entries of the leading Hankel matrix. Copies K indexes
squared-coordinate zeros with analytic multiplicity. The coefficient
formulas use the existing trace without a zero-location hypothesis. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.SpectralReview
open Complex Matrix
open ArtinPrimitiveRootsConjecture
variable (K : Type) [Field K] [NumberField K]

def term (m : ℕ) (x : ℂ) : ℂ := -x / ((9/4 : ℂ) - x)^(m+2)

theorem node_term (m : ℕ) (i : Copies K) :
    (q K i)^(m+1) - (9/4:ℂ)*(q K i)^(m+1+1) = term m i.1 := by
  have hx : (9/4:ℂ) - i.1 ≠ 0 := by
    have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
    push_cast at hn
    exact sub_ne_zero.mpr (fun e => hn (e.symm ▸ is_root K i))
  simp only [q, node, term, ofReal_div, ofReal_ofNat, pow_succ, inv_pow]
  field_simp
  ring

theorem difference_series (m : ℕ) :
    HasSum (fun i : Copies K => term m i.1)
      (arithmetic K m - (9/4:ℂ)*arithmetic K (m+1) - (1/2:ℂ)^m/16) := by
  have he : arithmetic K m - (9/4:ℂ)*arithmetic K (m+1) - (1/2:ℂ)^m/16 =
      atTwo K m - (9/4:ℂ)*atTwo K (m+1) := by
    rw [arithmetic_eq,arithmetic_eq]
    simp only [pow_succ]
    ring
  rw [he]
  exact ((powers K m).sub ((powers K (m+1)).mul_left (9/4:ℂ))).congr_fun (fun i => (node_term K m i).symm)

theorem absolute_terms (m : ℕ) :
    Summable (fun i : Copies K => ‖term m i.1‖) :=
  (difference_series K m).summable.norm

theorem coefficient_formula (m : ℕ) :
    (arithmetic K m).re - (9/4:ℝ)*(arithmetic K (m+1)).re =
      (1/2:ℝ)^m/16 + ∑' i : Copies K, (-i.1 / ((9/4:ℂ)-i.1)^(m+2)).re := by
  have ht := (Complex.hasSum_re (difference_series K m)).tsum_eq
  change (arithmetic K m).re - (9/4:ℝ)*(arithmetic K (m+1)).re =
    (1/2:ℝ)^m/16 + ∑' i : Copies K, (term m i.1).re
  rw [ht]
  have he : (1/2:ℂ)^m/16 = (((1/2:ℝ)^m/16:ℝ):ℂ) := by push_cast; rfl
  rw [he,sub_re,sub_re,ofReal_re,mul_re]
  norm_num

def entryValue (m : ℕ) : ℝ :=
  (9/8:ℝ)^m/16 + (9/4:ℝ)^m * ∑' i : Copies K, (term m i.1).re

theorem normalized_formula (m : ℕ) :
    normalized (9/4) (arithmetic K) m - normalized (9/4) (arithmetic K) (m+1) =
      entryValue K m := by
  have ht := coefficient_formula K m
  simp only [normalized,entryValue,term]
  rw [pow_succ (9/4:ℝ) m]
  rw [show (9/8:ℝ) = 9/4*(1/2) by norm_num, mul_pow]
  linear_combination (9/4:ℝ)^m * ht

theorem leading_formula (n : ℕ) :
    leading (9/4) (arithmetic K) n =
      Matrix.of (fun i j : Fin n => entryValue K (i.val+j.val+2)) := by
  ext i j
  exact normalized_formula K (i.val+j.val+2)

theorem determinant_formula (n : ℕ) :
    delta K n = (Matrix.of (fun i j : Fin n => entryValue K (i.val+j.val+2))).det :=
  congrArg Matrix.det (leading_formula K n)

/- Remove exactly the rank-one pole matrix in S5 before taking determinants.
   Equivalence of the two tests holds across all sizes. -/

def rootValue (m : ℕ) :=
  (9/4:ℝ)^m * ∑' i : Copies K, (term m i.1).re

theorem root_formula (m : ℕ) :
    normalized (9/4) (atTwo K) m - normalized (9/4) (atTwo K) (m+1) =
      rootValue K m := by
  have h : HasSum (fun i : Copies K => term m i.1)
      (atTwo K m - (9/4:ℂ)*atTwo K (m+1)) :=
    ((powers K m).sub ((powers K (m+1)).mul_left (9/4:ℂ))).congr_fun
      (fun i => (node_term K m i).symm)
  rw [rootValue,(Complex.hasSum_re h).tsum_eq,Complex.sub_re,Complex.mul_re]
  simp only [normalized]
  rw [pow_succ (9/4:ℝ) m]
  norm_num
  ring

theorem root_matrix (n : ℕ) :
    leading (9/4) (atTwo K) n =
      Matrix.of (fun i j : Fin n => rootValue K (i.val+j.val+2)) := by
  ext i j
  exact root_formula K (i.val+j.val+2)

def poleVector {n : ℕ} (i : Fin n) : ℝ := (9/8:ℝ)^(i.val+1) / 4

theorem split_matrix (n : ℕ) :
    leading (9/4) (arithmetic K) n =
      leading (9/4) (atTwo K) n + Matrix.vecMulVec poleVector poleVector := by
  rw [leading_formula,root_matrix]
  ext i j
  change entryValue K (i.val+j.val+2) = rootValue K (i.val+j.val+2) + poleVector i * poleVector j
  unfold entryValue rootValue poleVector
  rw [show i.val+j.val+2=i.val+1+(j.val+1) by omega,
    pow_add (9/8:ℝ) (i.val+1) (j.val+1)]
  ring

theorem field_iff_roots : DedekindZetaRH K ↔
    ∀ n, 0 < (leading (9/4) (atTwo K) n).det := by
  constructor
  · intro h n
    exact (positive_leading (by norm_num : (0:ℝ) < 9/4) (atTwo K)
      (fun _ _ hn => Q_positive K h hn 2) n).det_pos
  · intro h
    have hd : ∀ n, (leading (9/4) (atTwo K) n).PosDef :=
      (LiuMoments.H_positive _).mp h
    exact (field_iff_minors K).mpr fun N p =>
      ⟨2,compress_minor (by norm_num : (0:ℝ) < 9/4) (atTwo K) N p (hd (N+1))⟩

theorem remove_pole_test :
    (∀ n, 0 < delta K n) ↔
      ∀ n, 0 < (leading (9/4) (arithmetic K) n -
        Matrix.vecMulVec poleVector poleVector).det := by
  simp only [split_matrix, add_sub_cancel_right]
  exact (field_iff_leading K).symm.trans (field_iff_roots K)

theorem statement_iff_roots :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L] (n : ℕ),
        0 < (Matrix.of (fun i j : Fin n => rootValue L (i.val+j.val+2))).det := by
  simp only [← root_matrix]
  exact ⟨fun h L _ _ => (field_iff_roots L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
    fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_roots L).mpr (h L))⟩

theorem on_line (m : ℕ) (γ : ℝ) :
    (term m (-(γ:ℂ)^2)).re = γ^2 / (9/4+γ^2)^(m+2) := by
  rw [term, neg_neg, sub_neg_eq_add]
  norm_cast
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
     ← Complex.ofReal_add, Complex.ofReal_re]

#print axioms coefficient_formula
#print axioms absolute_terms
#print axioms determinant_formula
#print axioms split_matrix
#print axioms remove_pole_test
#print axioms statement_iff_roots
#print axioms on_line
end FieldTarget.NewtonReview.SquareTest.SpectralReview
end
