import Mathlib
/- The correction factor of the signed reciprocal of the ordered word series.
   No zero-free assumption on the input L-function, no special-function imports
   beyond Mathlib, and no need for a shared eigenbasis across different primes. -/
noncomputable section
open Filter Topology Set
namespace DeltaProduct
abbrev P := Nat.Primes
def x (a : P → ℂ) (p : P) (s : ℂ) := a p * Complex.exp (-s * Real.log p.val)
def err (a : P → ℂ) (n : ℕ) (p : P) (s : ℂ) := -(x a p s)^n
def corr (a : P → ℂ) (n : ℕ) (s : ℂ) := ∏' p, (1 + err a n p s)
def H (a b : P → ℂ) (n : ℕ) (L : ℂ → ℂ) := L * corr a n * corr b n

variable {a b : P → ℂ} {n : ℕ} {s : ℂ}
lemma base (p : P) : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt

lemma size (ha : ∀ p, ‖a p‖ = 1) (p : P) (s : ℂ) :
    ‖x a p s‖ = Real.exp (Real.log p.val * (-s.re)) := by
  rw [x,norm_mul,ha,one_mul,Complex.norm_exp]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,sub_zero,mul_comm (-s.re)]

lemma inside (ha : ∀ p, ‖a p‖ = 1) (p : P) (hs : 0 < s.re) :
    ‖x a p s‖ < 1 := by
  rw [size ha,Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg (Real.log_pos (base p)) (neg_neg_of_pos hs)

lemma converges (ha : ∀ p, ‖a p‖ = 1) (hs : 1 < n*s.re) :
    HasProd (fun p => 1 + err a n p s) (corr a n s) ∧
    AnalyticAt ℂ (corr a n) s ∧ corr a n s ≠ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hs)
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 1/(n:ℝ)<s.re from (div_lt_iff₀' n0).mpr hs)
  let U := {z : ℂ | δ < z.re}
  have o : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have mem : s ∈ U := hδ'
  have summ := Nat.Primes.summable_rpow.mpr
    (show -(n:ℝ)*δ < -1 by rw [neg_mul]; exact neg_lt_neg ((div_lt_iff₀' n0).mp hδ))
  have bd (p : P) (z : ℂ) (hz : z ∈ U) :
      ‖err a n p z‖ ≤ (p.val:ℝ)^(-(n:ℝ)*δ) := by
    have bp := base p
    rw [err,norm_neg,norm_pow,size ha,← Real.exp_natCast_mul,Real.rpow_def_of_pos (by linarith),
      Real.exp_le_exp]
    change δ < z.re at hz
    have := mul_nonneg (mul_nonneg n0.le (Real.log_pos bp).le) (sub_nonneg.mpr hz.le)
    linarith
  have diff (p : P) : DifferentiableOn ℂ (err a n p) U := by unfold err x; fun_prop
  have conv := Summable.hasProdLocallyUniformlyOn_one_add (f:=err a n) o summ
    (.of_forall bd) (fun p => (diff p).continuousOn)
  have df : DifferentiableOn ℂ (corr a n) U := by
    apply TendstoLocallyUniformlyOn.differentiableOn conv _ o
    exact .of_forall fun t => by unfold err x; fun_prop
  refine ⟨conv.hasProd mem,df.analyticOnNhd o s mem,?_⟩
  apply tprod_one_add_ne_zero_of_summable (f:=fun p => err a n p s)
  · intro p
    have small : ‖x a p s ^ n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (inside ha p (by linarith [show 0 < 1/(n:ℝ) by positivity])) hn.ne'
    rw [err,← sub_eq_add_neg,sub_ne_zero]
    intro h
    rw [← h,norm_one] at small
    exact lt_irrefl _ small
  · exact summ.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => bd p s mem)

theorem preserve (ha : ∀ p, ‖a p‖ = 1) (hb : ∀ p, ‖b p‖ = 1)
    (hs : 1 < n*s.re) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L s) :
    AnalyticAt ℂ (H a b n L) s ∧ (H a b n L s = 0 ↔ L s = 0) ∧
    analyticOrderAt (H a b n L) s = analyticOrderAt L s := by
  obtain ⟨_,da,na⟩ := converges ha hs
  obtain ⟨_,db,nb⟩ := converges hb hs
  refine ⟨(hL.mul da).mul db,by simp [H,na,nb],?_⟩
  rw [H,analyticOrderAt_mul (hL.mul da) db,analyticOrderAt_mul hL da,
    da.analyticOrderAt_eq_zero.mpr na,db.analyticOrderAt_eq_zero.mpr nb,add_zero,add_zero]

def localH (u v : ℂ) := 1+(u+v)+((u+v)^2-u*v)+(u+v)*u*v+(u*v)^2
theorem polynomial (u v : ℂ) :
    localH u v * ((1-u)*(1-v)) = (1-u^3)*(1-v^3) := by unfold localH; ring

theorem represent (ha : ∀ p, ‖a p‖ = 1) (hb : ∀ p, ‖b p‖ = 1)
    (hs : 1 < s.re) {L : ℂ → ℂ}
    (hL : HasProd (fun p => ((1-x a p s)*(1-x b p s))⁻¹) (L s)) :
    HasProd (fun p => localH (x a p s) (x b p s)) (H a b 3 L s) := by
  have t : 1 < (↑(3:ℕ) : ℝ)*s.re := by push_cast; linarith
  have e := (hL.mul (converges ha t).1).mul (converges hb t).1
  have ne (u : ℂ) (h : ‖u‖ < 1) : 1-u ≠ 0 := by
    rw [sub_ne_zero]
    intro k
    rw [← k,norm_one] at h
    exact lt_irrefl _ h
  refine e.congr_fun (fun p => ?_)
  have na := ne _ (inside ha p (by linarith : 0<s.re))
  have nb := ne _ (inside hb p (by linarith : 0<s.re))
  simp only [err,← sub_eq_add_neg]
  field_simp
  unfold localH
  ring

theorem telescope (u v : ℂ) (r : ℕ) :
    (∏ j ∈ Finset.range r, localH (u^(3^j:ℕ)) (v^(3^j:ℕ))) * ((1-u)*(1-v)) =
      (1-u^(3^r:ℕ))*(1-v^(3^r:ℕ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_comm _ (localH _ _),mul_assoc,ih,polynomial,
      pow_succ 3 r,pow_mul,pow_mul]

#print axioms converges
#print axioms preserve
#print axioms represent
#print axioms telescope
end DeltaProduct
