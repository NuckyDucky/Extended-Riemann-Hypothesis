import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chebyshev interpolation of a complex exponential on a real interval.
The projected error has enough real zeros to apply Rolle's theorem repeatedly.
The projection depends on the target error, so there is no factor of √2. -/

open Finset Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

namespace QuarticModel.LiuMoments
noncomputable section

private theorem derivativeZeros {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    {L : ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Icc 0 L ∧ f x = 0) :
    ∃ t : Finset ℝ, s.card ≤ t.card + 1 ∧ ∀ x ∈ t, x ∈ Set.Icc 0 L ∧ g x = 0 := by
  classical
  have hpair : ∀ x y : ℝ, x ∈ s → y ∈ s → x < y →
      ∃ u, u ∈ Set.Ioo x y ∧ g u = 0 := by
    intro x y hx hy hxy
    exact exists_hasDerivAt_eq_zero hxy
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      ((hs x hx).2.trans (hs y hy).2.symm) (fun t _ ↦ hd t)
  choose! u hu using hpair
  let t := ((s ×ˢ s).image (fun p ↦ u p.1 p.2)).filter
    (fun x ↦ x ∈ Set.Icc 0 L ∧ g x = 0)
  refine ⟨t, ?_, fun x hx ↦ (mem_filter.mp hx).2⟩
  refine card_le_of_interleaved fun x hx y hy hxy _ ↦ ?_
  obtain ⟨hc,hg⟩ := hu x y hx hy hxy
  refine ⟨u x y, mem_filter.mpr ⟨?_, ?_, hg⟩, hc⟩
  · exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩
  · exact ⟨(hs x hx).1.1.trans hc.1.le, hc.2.le.trans (hs y hy).1.2⟩

private theorem manyZeros (f : ℕ → ℝ → ℝ) (hd : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    {L : ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Icc 0 L ∧ f 0 x = 0)
    (k : ℕ) : ∃ t : Finset ℝ, s.card ≤ t.card + k ∧ ∀ x ∈ t, x ∈ Set.Icc 0 L ∧ f k x = 0 := by
  induction k with
  | zero => exact ⟨s, le_rfl, hs⟩
  | succ k ih =>
    obtain ⟨t,ht,ht'⟩ := ih
    obtain ⟨u,hu,hu'⟩ := derivativeZeros (hd k) ht'
    exact ⟨u, by omega, hu'⟩

private theorem derivativeZero (f : ℕ → ℝ → ℝ)
    (hd : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    {L : ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Icc 0 L ∧ f 0 x = 0)
    {k : ℕ} (hk : k < s.card) : ∃ x ∈ Set.Icc 0 L, f k x = 0 := by
  obtain ⟨t,ht,ht'⟩ := manyZeros f hd hs k
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
  exact ⟨x, ht' x hx⟩

private theorem propagatedBound (f : ℕ → ℝ → ℝ)
    (hd : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    {L : ℝ} (hL : 0 ≤ L) {s : Finset ℝ}
    (hs : ∀ x ∈ s, x ∈ Set.Icc 0 L ∧ f 0 x = 0)
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : n ≤ s.card)
    (hb : ∀ x ∈ Set.Icc 0 L, ‖f n x‖ ≤ B) {k : ℕ} (hk : k ≤ n) :
    ∀ x ∈ Set.Icc 0 L, ‖f k x‖ ≤ B * L^(n-k) := by
  induction hk using Nat.decreasingInduction with
  | self => simpa only [Nat.sub_self, pow_zero, mul_one] using hb
  | of_succ k hk ih =>
    intro x hx
    obtain ⟨y,hy,hy'⟩ := derivativeZero f hd hs (lt_of_lt_of_le hk hn)
    have hm := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f k) (f' := f (k+1)) (fun u _ ↦ (hd k u).hasDerivWithinAt) ih hy hx
    have hxy : ‖x-y‖ ≤ L := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [hx.1,hy.2], by linarith only [hx.2,hy.1]⟩
    rw [hy', sub_zero] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq ?_)
    rw [mul_assoc, ← pow_succ, show n-(k+1)+1 = n-k by omega]

/-- The roots of Tₙ shifted from [-1,1] to [0,2h]. -/
def nodes (h : ℝ) (n : ℕ) : Finset ℝ :=
  (T ℝ n).roots.toFinset.image (fun y ↦ h * (y+1))

theorem card_nodes {h : ℝ} (hh : 0 < h) (n : ℕ) : (nodes h n).card = n := by
  unfold nodes
  rw [card_image_of_injOn, roots_T_real, Finset.val_toFinset, card_image_of_injOn, card_range]
  · exact (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)
  · intro x _ y _ he
    exact add_right_cancel (mul_left_cancel₀ hh.ne' he)

private def shape (h : ℝ) (n : ℕ) : ℂ[X] :=
  (T ℂ n).comp (C (h:ℂ)⁻¹ * X - C 1)

private theorem shape_eval (h : ℝ) (n : ℕ) (x : ℝ) :
    (shape h n).eval (x:ℂ) = (((T ℝ n).eval (x/h-1) : ℝ) : ℂ) := by
  have hc := eval_map_apply (p := T ℝ n) Complex.ofRealHom (x/h-1)
  rw [map_T] at hc
  simp only [shape, eval_comp, eval_sub, eval_mul, eval_C, eval_X]
  rw [← show (T ℂ n).eval ((x/h-1 : ℝ) : ℂ) = (((T ℝ n).eval (x/h-1) : ℝ) : ℂ) from hc]
  push_cast
  rw [div_eq_mul_inv, mul_comm (x:ℂ)]

private theorem node_spec {h : ℝ} (hh : 0 < h) (n : ℕ) {x : ℝ} (hx : x ∈ nodes h n) :
    x ∈ Set.Icc 0 (2*h) ∧ (shape h n).eval (x:ℂ) = 0 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [Multiset.mem_toFinset, mem_roots (T_ne_zero ℝ n), IsRoot] at hy
  have hy' : |y| < 1 := by
    by_contra! h
    have := one_le_abs_eval_T_real n h
    rw [hy, abs_zero] at this
    norm_num at this
  obtain ⟨ha,hb⟩ := abs_lt.mp hy'
  constructor
  · exact ⟨mul_nonneg hh.le (by linarith), by nlinarith⟩
  · rw [shape_eval, mul_div_cancel_left₀ _ hh.ne', add_sub_cancel_right, hy, Complex.ofReal_zero]

private theorem shape_top {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℂ) :
    (derivative^[n] (shape h n)).eval x =
      (((n.factorial:ℝ) * 2^(n-1) / h^n : ℝ) : ℂ) := by
  have hc : (h:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  have hd : (C (h:ℂ)⁻¹ * X - C 1).natDegree = 1 := by
    rw [natDegree_sub_C, natDegree_C_mul_X _ hc]
  have hn : (shape h n).natDegree = n := by rw [shape, natDegree_comp, hd, natDegree_T, Int.natAbs_natCast, mul_one]
  have hl : (C (h:ℂ)⁻¹ * X - C 1).leadingCoeff = (h:ℂ)⁻¹ := by
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_C_mul_X]
    apply degree_lt_degree
    rw [natDegree_C, natDegree_C_mul_X _ hc]
    exact Nat.zero_lt_one
  have h0 := natDegree_iterate_derivative (shape h n) n
  rw [hn, Nat.sub_self] at h0
  rw [eq_C_of_natDegree_le_zero h0, eval_C, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  have hcoe : (shape h n).coeff n = (shape h n).leadingCoeff := by
    rw [leadingCoeff, hn]
  rw [hcoe, shape, leadingCoeff_comp (by omega : (C (h:ℂ)⁻¹ * X - C 1).natDegree ≠ 0),
    hl, leadingCoeff_T, natDegree_T, Int.natAbs_natCast]
  push_cast
  simp only [div_eq_mul_inv, inv_pow, mul_assoc]

/-- Interpolate the complex exponential t ↦ exp(z t) with degree less than n. -/
def interpolant (h : ℝ) (n : ℕ) (z : ℂ) : ℂ[X] :=
  Lagrange.interpolate (nodes h n) Complex.ofReal (fun x : ℝ ↦ Complex.exp (z * x))

private theorem at_node (h : ℝ) (n : ℕ) (z : ℂ) {x : ℝ} (hx : x ∈ nodes h n) :
    (interpolant h n z).eval (x:ℂ) = Complex.exp (z * x) :=
  Lagrange.eval_interpolate_at_node _ Complex.ofReal_injective.injOn hx

theorem degree_interpolant {h : ℝ} (hh : 0 < h) (n : ℕ) (z : ℂ) :
    (interpolant h n z).degree < n := by
  unfold interpolant
  have hi : Set.InjOn Complex.ofReal (nodes h n) := Complex.ofReal_injective.injOn
  simpa only [card_nodes hh] using
    Lagrange.degree_interpolate_lt (fun x : ℝ ↦ Complex.exp (z * x)) hi

private def projected (z : ℂ) (p q : ℂ[X]) (K v : ℂ) (k : ℕ) (x : ℝ) : ℝ :=
  (conj v * (z^k * Complex.exp (z*x) - (derivative^[k] p).eval (x:ℂ) -
    K * (derivative^[k] q).eval (x:ℂ))).re

private theorem projected_deriv (z : ℂ) (p q : ℂ[X]) (K v : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (projected z p q K v k) (projected z p q K v (k+1) x) x := by
  have he := (((hasDerivAt_id' (x : ℂ)).const_mul z).cexp).const_mul (z^k)
  have hp := (derivative^[k] p).hasDerivAt (x:ℂ)
  have hq := ((derivative^[k] q).hasDerivAt (x:ℂ)).const_mul K
  have hm := (((he.sub hp).sub hq).const_mul (conj v)).real_of_complex
  simp only [projected, Function.iterate_succ_apply', mul_one, pow_succ,
    show z^k * (Complex.exp (z*x) * z) = z^k * z * Complex.exp (z*x) by ring] at hm ⊢
  exact hm

private theorem projected_top {K V : ℂ} {A B : ℝ} (hA : 0 < A)
    (hb : ‖V‖ ≤ B) (h : (conj K * (V - K * (A:ℂ))).re = 0) :
    ‖K‖ ≤ B / A := by
  have hB := (norm_nonneg _).trans hb
  by_cases hk : K = 0
  · rw [hk, norm_zero]
    exact div_nonneg hB hA.le
  rw [mul_sub, ← mul_assoc (conj K) K, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, sub_eq_zero] at h
  apply (le_div_iff₀ hA).mpr
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hk)
  rw [← mul_assoc, ← sq, ← h]
  exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]; gcongr)

/-- Pointwise interpolation error, including the Chebyshev factor 2^(1-n). -/
theorem interpolant_error {h : ℝ} (hh : 0 < h) (n : ℕ) (z : ℂ)
    {A : ℝ} (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖Complex.exp (z*t)‖ ≤ A)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (2*h)) :
    ‖Complex.exp (z*x) - (interpolant h n z).eval (x:ℂ)‖ ≤
      A * (h * ‖z‖)^n / (2^(n-1) * n.factorial) := by
  classical
  let p := interpolant h n z
  let q := shape h n
  let K := (Complex.exp (z*x) - p.eval (x:ℂ)) / q.eval (x:ℂ)
  have hA := (norm_nonneg _).trans (hb x hx)
  by_cases hxn : x ∈ nodes h n
  · rw [at_node h n z hxn, sub_self, norm_zero]
    positivity
  have hnz : q.eval (x:ℂ) ≠ 0 := by
    rw [show q = shape h n from rfl, shape_eval, Complex.ofReal_ne_zero]
    intro he
    apply hxn
    refine mem_image.mpr ⟨x/h-1, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots (T_ne_zero ℝ n)]
      exact he
    · rw [sub_add_cancel, mul_div_cancel₀ _ hh.ne']
  have hval : Complex.exp (z*x) - p.eval (x:ℂ) = K * q.eval (x:ℂ) :=
    (div_mul_cancel₀ _ hnz).symm
  have hnodes : ∀ t ∈ insert x (nodes h n), t ∈ Set.Icc 0 (2*h) ∧
      projected z p q K K 0 t = 0 := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hx, by simp only [projected, pow_zero, one_mul, Function.iterate_zero_apply,
        hval, sub_self, mul_zero, Complex.zero_re]⟩
    · obtain ⟨ht',hq⟩ := node_spec hh n ht
      exact ⟨ht', by simp [projected, p, q, at_node h n z ht, hq]⟩
  have hn : n < (insert x (nodes h n)).card := by
    rw [card_insert_of_notMem hxn, card_nodes hh]
    exact Nat.lt_succ_self _
  obtain ⟨t,ht,ht'⟩ := derivativeZero _ (projected_deriv z p q K K) hnodes hn
  have hp := iterate_derivative_eq_zero_of_degree_lt (degree_interpolant hh n z)
  change derivative^[n] p = 0 at hp
  have hq := shape_top hh n (t:ℂ)
  change (derivative^[n] q).eval (t:ℂ) = _ at hq
  simp only [projected, hp, eval_zero, sub_zero, hq] at ht'
  have hk := projected_top (by positivity) (show ‖z^n * Complex.exp (z*t)‖ ≤ ‖z‖^n * A by
    rw [norm_mul, norm_pow]; gcongr; exact hb t ht) ht'
  have hq' : ‖q.eval (x:ℂ)‖ ≤ 1 := by
    rw [show q = shape h n from rfl, shape_eval, Complex.norm_real, Real.norm_eq_abs]
    apply abs_eval_T_real_le_one
    have hl := div_nonneg hx.1 hh.le
    have hr := (div_le_iff₀ hh).mpr hx.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change ‖Complex.exp (z*x) - p.eval (x:ℂ)‖ ≤ _
  rw [hval, norm_mul]
  refine (mul_le_mul_of_nonneg_left hq' (norm_nonneg K)).trans ?_
  rw [mul_one]
  exact hk.trans_eq (by rw [mul_pow, div_div_eq_mul_div]; ring)

/-- The endpoint jets of the same interpolant control the loss from rounding
the signed moments. This estimate requires no lower bound on node spacings. -/
theorem interpolant_coeff_error {h : ℝ} (hh : 0 < h) (n : ℕ) (z : ℂ)
    {A : ℝ} (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖Complex.exp (z*t)‖ ≤ A)
    {j : ℕ} (hj : j ≤ n) :
    ‖z^j - j.factorial * (interpolant h n z).coeff j‖ ≤
      ‖z‖^n * A * (2*h)^(n-j) := by
  let p := interpolant h n z
  let v := z^j - j.factorial * p.coeff j
  have hz : (0:ℝ) ∈ Set.Icc 0 (2*h) := ⟨le_rfl, by positivity⟩
  have hA := (norm_nonneg _).trans (hb 0 hz)
  have hs : ∀ t ∈ nodes h n, t ∈ Set.Icc 0 (2*h) ∧ projected z p 0 0 v 0 t = 0 := by
    intro t ht
    exact ⟨(node_spec hh n ht).1, by simp [projected, p, at_node h n z ht]⟩
  have htop : ∀ t ∈ Set.Icc 0 (2*h), ‖projected z p 0 0 v n t‖ ≤ ‖v‖ * (‖z‖^n * A) := by
    intro t ht
    have hp := iterate_derivative_eq_zero_of_degree_lt (degree_interpolant hh n z)
    simp only [projected, p, hp, eval_zero, zero_mul, sub_zero, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb t ht)
      (by positivity)) (norm_nonneg _)
  have he := propagatedBound _ (projected_deriv z p 0 0 v) (by positivity)
    hs (by positivity) (by rw [card_nodes hh]) htop hj 0 hz
  have heq : projected z p 0 0 v j 0 = ‖v‖^2 := by
    rw [projected, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul, sub_zero,
      ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (conj v * v).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at he
  change ‖v‖ ≤ _
  by_cases h0 : v = 0
  · rw [h0, norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
  rwa [← sq, ← mul_assoc]

#print axioms interpolant_error
#print axioms interpolant_coeff_error

end
end QuarticModel.LiuMoments
