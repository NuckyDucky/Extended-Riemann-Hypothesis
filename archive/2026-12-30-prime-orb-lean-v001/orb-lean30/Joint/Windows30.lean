import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Finite30
open Real
/-- Endpoint or stationary point, including a zero reading on a cell. -/
theorem cell (a b F g : ℝ) (ab : a ≤ b) (pf : 0 ≤ F) (pg : 0 ≤ g) :
    ∃ x ∈ Set.Icc a b, (x = a ∨ x = b ∨ (0 < g ∧ x = b + F/g - 2)) ∧
      ∀ y ∈ Set.Icc a b, exp (y/2) * (F + g*(b-y)) ≤ exp (x/2) * (F + g*(b-x)) := by
  have test (x : ℝ) (hx : x ≤ b) (y : ℝ)
      (h : 0 ≤ (x-y)*(F+g*(b-x)-2*g)) :
      exp (y/2) * (F + g*(b-y)) ≤ exp (x/2) * (F + g*(b-x)) := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((x-y)/2))
      (add_nonneg pf (mul_nonneg pg (sub_nonneg.mpr hx)))
    calc
      _ ≤ exp (y/2) * (exp ((x-y)/2) * (F + g*(b-x))) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← exp_add, show y/2+(x-y)/2=x/2 by ring]
  by_cases l : F+g*(b-a) ≤ 2*g
  · exact ⟨a,⟨le_rfl,ab⟩,Or.inl rfl,fun y hy =>
      test a ab y (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.1) (sub_nonpos.mpr l))⟩
  by_cases r : 2*g ≤ F
  · refine ⟨b,⟨ab,le_rfl⟩,Or.inr (Or.inl rfl),fun y hy => test b le_rfl y ?_⟩
    exact mul_nonneg (sub_nonneg.mpr hy.2) (by simpa using sub_nonneg.mpr r)
  have gp : 0 < g := by linarith
  let x := b+F/g-2
  have hx : F+g*(b-x)-2*g=0 := by unfold x; field_simp; ring
  have xa : a ≤ x := by
    by_contra! ax
    linarith [mul_pos gp (sub_pos.mpr ax)]
  have xb : x ≤ b := by
    by_contra! bx
    linarith [mul_pos gp (sub_pos.mpr bx)]
  exact ⟨x,⟨xa,xb⟩,Or.inr (Or.inr ⟨gp,rfl⟩),fun y _ => test x xb y (by rw [hx,mul_zero])⟩

/-- Optimize the whole weighted reading, independently on each cell. -/
theorem envelope {ι α : Type} [Fintype ι] (legal : ι → Finset α)
    (ne : ∀ i, (legal i).Nonempty) (reading : ι → α → ℝ) :
    ∃ k : ι → α, (∀ i, k i ∈ legal i) ∧
      ∀ f : ι → α, (∀ i, f i ∈ legal i) →
        ∑ i, reading i (f i) ≤ ∑ i, reading i (k i) := by
  classical
  choose k hk h using fun i => Finset.exists_max_image (legal i) (reading i) (ne i)
  exact ⟨k,hk,fun f hf => Finset.sum_le_sum fun i _ => h i _ (hf i)⟩

/-- Reduction of positive-denominator affine ratios to vertex tests. -/
theorem vertices {ι : Type} [Fintype ι] (w f h : ι → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < h i) (sum : 0 < ∑ i, w i * h i)
    (test : ∀ i, f i / h i ≤ B) :
    (∑ i, w i * f i) / (∑ i, w i * h i) ≤ B := by
  rw [div_le_iff₀ sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp i)).mp (test i)) (hw i)

#print axioms cell
#print axioms envelope
#print axioms vertices
end Finite30
namespace Joint30
open Real
/-- Explicit absolute constant in the two-grid-error and trimming budget. -/
theorem gridBudget (Q R b M W g s N : ℝ) (bp : 0 < b) (rp : 0 < R)
    (mp : 0 < M) (wp : 0 ≤ W) (gp : 0 < g)
    (hs : s = √(b*R) / M^50) (sq : s ≤ Q) (qr : Q ≤ 2*R)
    (count : N ≤ (↑⌈Q/s⌉₊ + 2 : ℝ) * (1 + 2*R/Q)) :
    2*s*W/g + 2*s*W/g + 4*b*N*W/(g*M^100) ≤ 68*W*√(b*R)/(g*M^50) := by
  have sp : 0 < s := by rw [hs]; exact div_pos (Real.sqrt_pos.mpr (mul_pos bp rp)) (pow_pos mp _)
  have qp := sp.trans_le sq
  have cell : (↑⌈Q/s⌉₊ + 2 : ℝ) ≤ 4*Q/s := by
    have hh := Nat.ceil_lt_add_one (div_nonneg qp.le sp.le)
    have one := (one_le_div sp).mpr sq
    rw [mul_div_assoc]
    linarith
  have hn : N ≤ 16*R/s := by
    calc
      N ≤ _ := count
      _ ≤ (4*Q/s) * (4*R/Q) := by
        refine mul_le_mul cell ?_ (add_nonneg zero_le_one (div_nonneg (by linarith) qp.le))
          (div_nonneg (by linarith) sp.le)
        field_simp
        linarith
      _ = _ := by field_simp; ring
  have ss : s^2*M^100 = b*R := by
    rw [hs, div_pow, ← pow_mul, show 50*2=100 by decide, Real.sq_sqrt (mul_pos bp rp).le]
    exact div_mul_cancel₀ _ (pow_pos mp _).ne'
  have nh := mul_le_mul_of_nonneg_left ((le_div_iff₀ sp).mp hn) bp.le
  have cut : b*N ≤ 16*s*M^100 := by
    apply le_of_mul_le_mul_right _ sp
    linarith
  have hcut := mul_le_mul_of_nonneg_right cut wp
  have root : √(b*R) = s*M^50 := by rw [hs, div_mul_cancel₀ _ (pow_pos mp _).ne']
  rw [root]
  field_simp
  linarith
#print axioms gridBudget
end Joint30
namespace Finite30
open Real
/-- Only one of the integers needs an upper bound. Covers the possibly large q^k. -/
theorem logGap (a b : ℕ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) (ne : a ≠ b)
    (Z : ℝ) (hz : (a : ℝ) ≤ Z) :
    1 / (Z+1) ≤ |log (a : ℝ) - log (b : ℝ)| := by
  have aux (x y : ℝ) (px : 0 < x) (py : 0 < y) (h : x+1 ≤ y) :
      1/(x+1) ≤ log y - log x := by
    have hx : 0 < x+1 := by linarith
    calc
      1/(x+1) = 1 - ((x+1)/x)⁻¹ := by rw [inv_div]; field_simp; ring
      _ ≤ log ((x+1)/x) := Real.one_sub_inv_le_log_of_pos (div_pos hx px)
      _ ≤ _ := by rw [Real.log_div hx.ne' px.ne']; linarith [Real.log_le_log hx h]
  rcases lt_or_gt_of_ne ne with h|h
  · have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (a : ℝ) + 1) (by linarith : (a : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ ha hb hab).trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have hba : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact (one_div_le_one_div_of_le (by linarith : 0 < (b : ℝ) + 1) (by linarith : (b : ℝ)+1 ≤ Z+1)).trans
      ((aux _ _ hb ha hba).trans (le_abs_self _))
#print axioms logGap
end Finite30
