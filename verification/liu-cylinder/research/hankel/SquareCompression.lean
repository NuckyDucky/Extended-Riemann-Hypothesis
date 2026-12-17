import SquareLeading
import SquareArithmetic

/-! Compress one unfiltered Hankel matrix to the two polynomial columns
p and Xp. Rescale each coordinate once to undo the field normalization.
An ordinary Cauchy-Schwarz inequality then gives the adjacent determinant. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Matrix

def normalized (a : ℝ) (b : ℕ → ℂ) (k : ℕ) := a^k * (b k).re
def leading (a : ℝ) (b : ℕ → ℂ) :=
  LiuMoments.H (LiuMoments.diff (normalized a b))

def column {N M : ℕ} (a : ℝ) (p : ℕ → ℝ) (e : Fin N → Fin M) : Fin M → ℝ :=
  ∑ i : Fin N, Pi.single (e i) (p i / a^(e i).val)

theorem entry {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ)
    {M : ℕ} (i j : Fin M) (x y : ℝ) :
    x/a^i.val * (leading a b M i j * (y/a^j.val)) =
      a^2 * (x*y*((b (i.val+j.val+2)).re - a*(b (i.val+j.val+2+1)).re)) := by
  simp only [leading,LiuMoments.H,LiuMoments.diff,normalized,Matrix.of_apply,pow_add,pow_one]
  field_simp

theorem compressed {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ) {N M : ℕ} (p : ℕ → ℝ)
    (e f : Fin N → Fin M) (r t : ℕ)
    (he : ∀ i, (e i).val = i.val + r) (hf : ∀ i, (f i).val = i.val + t) :
    column a p e ⬝ᵥ (leading a b M *ᵥ column a p f) =
      a^2 * Q a b N p (r+t+2) := by
  rw [column,column,Matrix.mulVec_sum,sum_dotProduct,Q_real]
  simp_rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [single_dotProduct]
  change p i / a^(e i).val * ((fun k => leading a b M (e i) k) ⬝ᵥ
    Pi.single (f j) (p j / a^(f j).val)) = _
  rw [dotProduct_single,entry ha,he,hf,show i.val+r+(j.val+t)+2=r+t+2+i.val+j.val by omega]

theorem compress_minor {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ)
    (h : (leading a b (N+1)).PosDef) : 0 ≤ minor a b N p 2 := by
  let e : Fin N → Fin (N+1) := Fin.castSucc
  let f : Fin N → Fin (N+1) := Fin.succ
  have he (i : Fin N) : (e i).val = i.val+0 := rfl
  have hf (i : Fin N) : (f i).val = i.val+1 := rfl
  have hs := h.star_dotProduct_mulVec_mul_le (column a p e) (column a p f)
  simp only [star_trivial,compressed ha b p e f _ _ he hf,compressed ha b p e e _ _ he he,
    compressed ha b p f f _ _ hf hf] at hs
  have h' : 0 ≤ a^4 * minor a b N p 2 := by
    rw [minor]
    convert sub_nonneg.mpr hs using 1
    norm_num
    ring
  exact nonneg_of_mul_nonneg_right h' (by positivity)

theorem positive_leading {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ)
    (h : ∀ (N : ℕ) (p : ℕ → ℝ), (∃ i < N, p i ≠ 0) → 0 < Q a b N p 2)
    (n : ℕ) : (leading a b n).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) ?_
  · ext i j
    simp [leading,LiuMoments.H,add_comm]
  intro x hx
  let p := fun i : ℕ => if hi : i < n then x ⟨i,hi⟩ * a^i else 0
  have hp : ∃ i < n, p i ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    refine ⟨i.val,i.isLt,?_⟩
    rw [show p i.val = x i * a^i.val by simp [p]]
    exact mul_ne_zero hi (pow_ne_zero _ ha.ne')
  have he : column a p (id : Fin n → Fin n) = x := by
    funext i
    rw [column,Finset.sum_apply,sum_eq_single i]
    · simp [p,mul_div_cancel_right₀ _ (pow_ne_zero i.val ha.ne')]
    · intro j _ hj; exact Pi.single_eq_of_ne (Ne.symm hj) _
    · simp
  have h₀ (i : Fin n) : (id i).val = i.val+0 := rfl
  have hc := compressed ha b p id id 0 0 h₀ h₀
  rw [he] at hc
  rw [star_trivial,hc]
  exact mul_pos (sq_pos_of_pos ha) (h n p hp)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.compress_minor
#print axioms FieldTarget.NewtonReview.SquareTest.positive_leading
