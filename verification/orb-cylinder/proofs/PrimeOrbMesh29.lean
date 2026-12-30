import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import LiuPrime
import Mathlib.Tactic.FunProp

/-! Complex interpolation on a real mesh, including extrapolation.
Translate the desired point to zero before applying these results. -/
noncomputable section
namespace FieldTarget.MeshTilt
open Finset Polynomial
open scoped Nat
set_option maxHeartbeats 780000

def term (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ * z^n * iteratedDeriv n f 0

theorem term_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H M r : ℝ} (hH : 0 < H) (_hM : 0 ≤ M)
    (hF : ∀ z ∈ Metric.sphere (0:ℂ) H, ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r * H) (n : ℕ) :
    ‖term f z n‖ ≤ M * r^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hH
    hf.diffContOnCl hF
  rw [term, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (r*H)^n * (n.factorial * M / H^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
        (by positivity)) h (norm_nonneg _) (by have := (norm_nonneg _).trans hz; positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp

theorem taylor_error {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H M r : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hF : ∀ z ∈ Metric.sphere (0:ℂ) H, ‖f z‖ ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r * H) (m : ℕ) :
    ‖f z - ∑ n ∈ range m, term f z n‖ ≤ M * r^m * (1-r)⁻¹ := by
  have hs : HasSum (term f z) (f z) := by
    unfold term
    simpa only [sub_zero, smul_eq_mul, mul_assoc] using
      Complex.hasSum_taylorSeries_of_entire hf 0 z
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr hr').mul_left (M*r^m)) ?_
  intro n
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using
    term_bound hf hH hM hF hz (n+m)

def weight (m : ℕ) (z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (Lagrange.basis (range m) z i).eval 0

theorem moment {m : ℕ} {z : ℕ → ℂ} (hinj : Set.InjOn z (range m)) {k : ℕ}
    (hk : k < m) : ∑ i ∈ range m, weight m z i * z i ^ k = (0:ℂ)^k := by
  have h : ((X:ℂ[X])^k).degree < (range m).card := by
    rw [degree_X_pow, card_range]
    exact_mod_cast hk
  have e := congrArg (fun p : ℂ[X] => p.eval 0) (Lagrange.eq_interpolate hinj h)
  simpa only [Lagrange.interpolate_apply, eval_pow, eval_X, eval_finsetSum,
    eval_mul, eval_C, weight, mul_comm] using e.symm

theorem exact_terms {m : ℕ} {z : ℕ → ℂ} (hinj : Set.InjOn z (range m))
    (hm : 0 < m) (f : ℂ → ℂ) :
    ∑ i ∈ range m, weight m z i * (∑ n ∈ range m, term f (z i) n) = f 0 := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range m, term f 0 n := by
      refine sum_congr rfl fun n hn => ?_
      unfold term
      rw [← moment hinj (mem_range.mp hn)]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
      · simp [term]
      · intro i _ hi
        simp [term, zero_pow hi]

/-- The observed values can contain both cutoff error and roundoff. -/
theorem interpolate_error {m : ℕ} {z : ℕ → ℂ} (hinj : Set.InjOn z (range m))
    (hm : 0 < m) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H M r : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hF : ∀ z ∈ Metric.sphere (0:ℂ) H, ‖f z‖ ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) (hz : ∀ i < m, ‖z i‖ ≤ r * H)
    (y : ℕ → ℂ) {e : ℝ} (he : ∀ i < m, ‖y i - f (z i)‖ ≤ e) :
    ‖(∑ i ∈ range m, weight m z i * y i) - f 0‖ ≤
      (∑ i ∈ range m, ‖weight m z i‖) * (e + M*r^m*(1-r)⁻¹) := by
  rw [← exact_terms hinj hm f, ← sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := mem_range.mp hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (z i)) _).trans
    (add_le_add (he i h) (taylor_error hf hH hM hF hr hr' (hz i h) m))

end FieldTarget.MeshTilt
end
#print axioms FieldTarget.MeshTilt.term_bound
#print axioms FieldTarget.MeshTilt.taylor_error
#print axioms FieldTarget.MeshTilt.moment
#print axioms FieldTarget.MeshTilt.interpolate_error

/-! A norm estimate for equally spaced and separated interpolation nodes. -/
noncomputable section
namespace FieldTarget.MeshTilt
open Finset Real Polynomial
set_option maxHeartbeats 640000

private theorem factors (x : ℝ) (n : ℕ) :
    (∏ j ∈ range n, x / ((j:ℝ)+1)) = x^n / n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, div_mul_div_comm, mul_comm (n.factorial:ℝ)]

theorem basis_bound {z : ℕ → ℂ} {m i : ℕ} (hi : i < m) {d R : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R) (hz : ∀ j < m, ‖z j‖ ≤ R)
    (hsep : ∀ j k, j < k → k < m → d * ((k-j:ℕ):ℝ) ≤ ‖z j - z k‖) :
    ‖(Lagrange.basis (range m) z i).eval 0‖ ≤ exp (2*(R/d)) := by
  let g := fun j => if j = i then (1:ℝ) else ‖z j‖ / ‖z i - z j‖
  have same : ‖(Lagrange.basis (range m) z i).eval 0‖ =
      ∏ j ∈ range m, g j := by
    rw [Lagrange.basis, eval_prod, norm_prod, ← prod_erase_mul _ g (mem_range.mpr hi)]
    rw [show g i = 1 by simp [g], mul_one]
    refine prod_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    simp [g, hn, Lagrange.basisDivisor, div_eq_inv_mul]
  have gpos (j : ℕ) : 0 ≤ g j := by unfold g; split <;> positivity
  have basic {j n : ℕ} (hj : j < m) (hne : j ≠ i)
      (h : d * ((n:ℝ)+1) ≤ ‖z i - z j‖) :
      g j ≤ R/d / ((n:ℝ)+1) := by
    unfold g
    rw [ite_eq_right hne, div_div]
    exact div_le_div₀ hR (hz j hj) (by positivity) h
  let n := m-i-1
  have hn : m = i + (n+1) := by unfold n; omega
  have left : (∏ j ∈ range i, g j) ≤ exp (R/d) := by
    rw [← prod_range_reflect g i]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (R/d) (div_nonneg hR hd.le) i)
    rw [← factors]
    refine prod_le_prod₀ (fun _ _ => gpos _) fun j hj => ?_
    have lt := mem_range.mp hj
    apply basic (by omega) (by omega)
    have h := hsep (i-1-j) i (by omega) hi
    rw [norm_sub_rev, show i-(i-1-j) = j+1 by omega, Nat.cast_add, Nat.cast_one] at h
    exact h
  have right : (∏ j ∈ range n, g (i+(j+1))) ≤ exp (R/d) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (R/d) (div_nonneg hR hd.le) n)
    rw [← factors]
    refine prod_le_prod₀ (fun _ _ => gpos _) fun j hj => ?_
    have lt := mem_range.mp hj
    apply basic (by omega) (by omega)
    have h := hsep i (i+(j+1)) (by omega) (by omega)
    rw [show i+(j+1)-i = j+1 by omega, Nat.cast_add, Nat.cast_one] at h
    exact h
  rw [same, hn, prod_range_add, prod_range_succ', add_zero,
    show g i = 1 by simp [g], mul_one, two_mul, Real.exp_add]
  exact mul_le_mul left right (prod_nonneg (fun _ _ => gpos _)) (exp_pos _).le

theorem weights_bound {z : ℕ → ℂ} {m : ℕ} {d R : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R) (hz : ∀ j < m, ‖z j‖ ≤ R)
    (hsep : ∀ j k, j < k → k < m → d * ((k-j:ℕ):ℝ) ≤ ‖z j - z k‖) :
    ∑ i ∈ range m, ‖(Lagrange.basis (range m) z i).eval 0‖ ≤ m * exp (2*(R/d)) := by
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range m) (fun _ hi => basis_bound (mem_range.mp hi) hd hR hz hsep)

end FieldTarget.MeshTilt
end
#print axioms FieldTarget.MeshTilt.basis_bound
#print axioms FieldTarget.MeshTilt.weights_bound

/-! An entire comparison for the Gaussian with an explicit finite cutoff error. -/
noncomputable section
namespace FieldTarget.MeshTilt
open Finset Real LiuPrime
open scoped Classical
set_option maxHeartbeats 750000

def wave (v a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((a:ℂ)-z)^2 * (((2*v)⁻¹:ℝ):ℂ))

theorem wave_real (v a t : ℝ) :
    wave v a t = (exp (-(a-t)^2/(2*v)) : ℝ) := by
  unfold wave
  rw [div_eq_mul_inv, Complex.ofReal_exp]
  push_cast
  rfl

theorem wave_bound {v : ℝ} (hv : 0 < v) (a : ℝ) {z : ℂ} {H : ℝ} (hz : ‖z‖ = H) :
    ‖wave v a z‖ ≤ exp (H^2/(2*v)) := by
  rw [wave, Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : z.im^2 ≤ H^2 := by
    rw [← hz, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z) 2
  simp only [Complex.neg_re, sq, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub]
  nlinarith [sq_nonneg (a-z.re)]

variable {P : Type*}

def envelope (S : Finset P) (v : ℝ) (a : P → ℝ) (b : P → ℂ) (z : ℂ) :=
  ∑ p ∈ S, b p * wave v (a p) z

theorem entire (S : Finset P) (v : ℝ) (a : P → ℝ) (b : P → ℂ) :
    Differentiable ℂ (envelope S v a b) := by
  unfold envelope wave
  fun_prop

theorem disk (S : Finset P) {v H : ℝ} (hv : 0 < v) (a : P → ℝ) (b : P → ℂ) :
    ∀ z ∈ Metric.sphere (0:ℂ) H,
      ‖envelope S v a b z‖ ≤ (∑ p ∈ S, ‖b p‖) * exp (H^2/(2*v)) := by
  intro z hz
  have h : ‖z‖ = H := by simpa [Metric.mem_sphere] using hz
  rw [envelope, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (wave_bound hv _ h) (norm_nonneg _)

theorem wave_tail {v h a t : ℝ} (hv : 0 < v) (hh : 0 ≤ h) (hx : h ≤ |a-t|) :
    ‖wave v a (t:ℂ)‖ ≤ exp (-h^2/(2*v)) := by
  rw [wave_real, Complex.norm_of_nonneg (exp_pos _).le, Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [neg_le_neg_iff, ← sq_abs (a-t)]
  exact pow_le_pow_left₀ hh hx _

theorem cutoff {S A : Finset P} (hs : A ⊆ S) {v h : ℝ}
    (hv : 0 < v) (hh : 0 ≤ h) (a : P → ℝ) (b : P → ℂ) (t : ℝ)
    (hout : ∀ p ∈ S, p ∉ A → h ≤ |a p - t|) :
    ‖envelope S v a b (t:ℂ) - envelope A v a b (t:ℂ)‖ ≤
      (∑ p ∈ S, ‖b p‖) * exp (-h^2/(2*v)) := by
  rw [envelope, envelope, ← sum_sdiff_eq_sub hs, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s := S) (t := A)) (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (wave_tail hv hh (hout p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)) (norm_nonneg _)

/-- The real normalization used by LiuPrime.gaussian. -/
theorem real_envelope (A : Finset P) (v : ℝ) (a f : P → ℝ) (t : ℝ) :
    envelope A v a (fun p => ((f p / sqrt (2*π*v) : ℝ) : ℂ)) (t:ℂ) =
      ((∑ p ∈ A, f p * gaussian v (a p-t) : ℝ) : ℂ) := by
  rw [envelope, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [wave_real, gaussian, ← Complex.ofReal_mul]
  congr 1
  ring

end FieldTarget.MeshTilt
end
#print axioms FieldTarget.MeshTilt.wave_bound
#print axioms FieldTarget.MeshTilt.entire
#print axioms FieldTarget.MeshTilt.disk
#print axioms FieldTarget.MeshTilt.cutoff
#print axioms FieldTarget.MeshTilt.real_envelope

noncomputable section
namespace FieldTarget.MeshTilt
open Finset Real
open scoped Classical
set_option maxHeartbeats 960000
variable {P : Type*}

theorem sampled {S : Finset P} (A : ℕ → Finset P) (a : P → ℝ) (b : P → ℂ)
    {v h H e r d R : ℝ} (hv : 0 < v) (hh : 0 ≤ h) (hH : 0 < H)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hr' : r < 1) (hd : 0 < d) (hR : 0 ≤ R) (hb : R ≤ r*H)
    {m : ℕ} (hm : 0 < m) (t : ℕ → ℝ) (ht : ∀ i < m, |t i| ≤ R)
    (hinj : Set.InjOn (fun i => (t i:ℂ)) (range m))
    (hsep : ∀ j k, j < k → k < m → d * ((k-j:ℕ):ℝ) ≤ ‖(t j:ℂ) - (t k:ℂ)‖)
    (hs : ∀ i < m, A i ⊆ S) (hout : ∀ i < m, ∀ p ∈ S, p ∉ A i → h ≤ |a p-t i|)
    (y : ℕ → ℂ) (hy : ∀ i < m, ‖y i - envelope (A i) v a b (t i:ℂ)‖ ≤ e) :
    ‖(∑ i ∈ range m, weight m (fun k => (t k:ℂ)) i * y i) - envelope S v a b 0‖ ≤
      m * exp (2*(R/d)) *
        (e + (∑ p ∈ S, ‖b p‖) * exp (-h^2/(2*v)) +
        ((∑ p ∈ S, ‖b p‖) * exp (H^2/(2*v))) * r^m * (1-r)⁻¹) := by
  have ht' (i : ℕ) (hi : i < m) : ‖(t i : ℂ)‖ ≤ R := by
    simpa using ht i hi
  have err (i : ℕ) (hi : i < m) : ‖y i - envelope S v a b (t i:ℂ)‖ ≤
      e + (∑ p ∈ S, ‖b p‖) * exp (-h^2/(2*v)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (envelope (A i) v a b (t i:ℂ)) _).trans
      (add_le_add (hy i hi) ?_)
    rw [norm_sub_rev]
    exact cutoff (hs i hi) hv hh a b _ (hout i hi)
  refine (interpolate_error hinj hm (entire S v a b) hH (by positivity)
    (disk S hv a b) hr hr' (fun i hi => (ht' i hi).trans hb) y err).trans ?_
  apply mul_le_mul_of_nonneg_right (weights_bound hd hR ht' hsep)
  have := sub_pos.mpr hr'
  positivity

end FieldTarget.MeshTilt
end
#print axioms FieldTarget.MeshTilt.sampled
