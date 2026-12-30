import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import RecursiveBudget
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! §42. Extract one residue from the complete block. The inverse row
is constructed by interpolation so the conditioning constant depends
only on the distinct poles, not on the moving roots or block start. -/
noncomputable section
namespace OrbBlock
open Finset Polynomial
open scoped BigOperators
variable {h : ℕ}

def row (v : Fin h → ℂ) (i : Fin h) :=
  ∏ j ∈ univ.erase i, (X - C (v j) : Polynomial ℂ)

theorem degree_row (v : Fin h → ℂ) (i : Fin h) : (row v i).natDegree < h := by
  unfold row
  refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
  have hh : 0 < h := Nat.zero_lt_of_lt i.isLt
  simpa using Nat.sub_lt hh (by decide : 0 < 1)

theorem isolate (v : Fin h → ℂ) (i : Fin h) (a : Fin h → ℂ) :
    (∑ k ∈ range h, (row v i).coeff k * ∑ j, a j * v j ^ k) =
    (row v i).eval (v i) * a i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (j : Fin h) :
      (∑ k ∈ range h, (row v i).coeff k * (a j * v j^k)) =
      (row v i).eval (v j)*a j := by
    rw [eval_eq_sum_range' (degree_row v i), Finset.sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [e]
  refine sum_eq_single i ?_ (by simp)
  intro j _ hji
  rw [row,eval_prod]
  have hz : (∏ k ∈ univ.erase i, (X - C (v k) : Polynomial ℂ).eval (v j)) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ _⟩) (by simp)
  rw [hz,zero_mul]

theorem control {v : Fin h → ℂ} (hv : Function.Injective v) (i : Fin h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : Fin h → ℂ) (M : ℝ), 0 ≤ M →
      (∀ k < h, ‖∑ j, a j * v j ^ k‖ ≤ M) → c * ‖a i‖ ≤ M := by
  let S := ∑ k ∈ range h, ‖(row v i).coeff k‖
  have hs : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hn : (row v i).eval (v i) ≠ 0 := by
    rw [row,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    simpa using sub_ne_zero.mpr (hv.ne (mem_erase.mp hj).1.symm)
  refine ⟨‖(row v i).eval (v i)‖ / (1+S), div_pos (norm_pos_iff.mpr hn) (by positivity),?_⟩
  intro a M hM hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),←norm_mul,←isolate]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range h, ‖(row v i).coeff k‖ * M := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound k (mem_range.mp hk)) (norm_nonneg _)
    _ = S*M := by rw [← sum_mul]
    _ ≤ M*(1+S) := by linarith

#print axioms control

/-- Formula for the pole contribution to consecutive Taylor coefficients.
The polynomial is written in monic factored form, with repeated roots permitted. -/
def atom (ξ ν : Fin h → ℂ) {m : ℕ} (z : Fin m → ℂ) (K : ℕ) (i : Fin h) :=
  ν i * (∏ r, (ξ i - z r)) * (ξ i)⁻¹ ^ (K+1)

def poles (ξ ν : Fin h → ℂ) {m : ℕ} (z : Fin m → ℂ) (k : ℕ) :=
  ∑ i, atom ξ ν z k i

/-- The constant is chosen before the moving polynomial and the block start.
For the application take K=m², h≤m and M a bound on all residuals.
L is the error in the residue formula plus the replacement error. -/
theorem residue_floor {ξ : Fin h → ℂ} (hξ : Function.Injective ξ)
    (ν : Fin h → ℂ) (i : Fin h) (hi : ν i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (z : Fin m → ℂ) (K : ℕ)
      (δ M L : ℝ) (read : ℕ → ℂ),
      0 ≤ δ → (∀ r, δ ≤ ‖ξ i - z r‖) →
      (∀ k < h, ‖read (K+k)‖ ≤ M) →
      (∀ k < h, ‖read (K+k) + poles ξ ν z (K+k)‖ ≤ L) →
      c * δ^m * (‖ξ i‖⁻¹)^(K+1) - L ≤ M := by
  let v := fun j => (ξ j)⁻¹
  have hv : Function.Injective v := fun _ _ e => hξ (inv_injective e)
  obtain ⟨c,hc,ctrl⟩ := control hv i
  refine ⟨c*‖ν i‖, mul_pos hc (norm_pos_iff.mpr hi),?_⟩
  intro m z K δ M L read hδ sep mBound lBound
  have hh := Nat.zero_lt_of_lt i.isLt
  have hm := (norm_nonneg _).trans (mBound 0 hh)
  have hl := (norm_nonneg _).trans (lBound 0 hh)
  have hrow (k : ℕ) (hk : k < h) :
      ‖∑ j, atom ξ ν z K j * v j ^ k‖ ≤ M+L := by
    have eq : (∑ j, atom ξ ν z K j * v j ^ k) = poles ξ ν z (K+k) := by
      refine sum_congr rfl fun j _ => ?_
      unfold atom v
      rw [show K+k+1=K+1+k by omega,pow_add _ (K+1) k,mul_assoc]
    rw [eq]
    have e := norm_sub_le (read (K+k) + poles ξ ν z (K+k)) (read (K+k))
    rw [add_sub_cancel_left] at e
    linarith [lBound k hk,mBound k hk]
  have step := ctrl _ (M+L) (add_nonneg hm hl) hrow
  unfold atom at step
  rw [norm_mul,norm_mul,norm_pow,norm_inv,norm_prod] at step
  have prod : δ^m ≤ ∏ r, ‖ξ i - z r‖ := by
    simpa using (prod_le_prod₀ (s := univ) (fun _ _ => hδ) (fun r _ => sep r))
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ step
  calc
    _ ≤ c*‖ν i‖*(∏ r, ‖ξ i-z r‖)*(‖ξ i‖⁻¹)^(K+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)
    _ = _ := by ring


#print axioms residue_floor


open Filter Topology Real
def growthTerm (c d x : ℝ) (n : ℕ) := c*d^n*x^(n^2)

/-- Terms exponential in n (including the pole-distance penalty) are
absorbed by any strict gap between the two quadratic exponential rates. -/
theorem dominates {a b x c d y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hc : 0 < c) (hd : 0 < d) (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, growthTerm a b x n < growthTerm c d y n := by
  have hy := hx.trans hxy
  have gap := sub_pos.mpr (Real.log_lt_log hx hxy)
  obtain ⟨N,hN⟩ := exists_nat_gt ((|Real.log a - Real.log c| + |Real.log b - Real.log d|) /
    (Real.log y - Real.log x))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have u := mul_lt_mul_of_pos_right ((div_lt_iff₀ gap).mp (hN.trans_le hN')) (by linarith : (0:ℝ)<n)
  have e := mul_le_mul_of_nonneg_right (le_abs_self (Real.log b - Real.log d)) (show (0:ℝ) ≤ n by positivity)
  have f := (le_abs_self (Real.log a - Real.log c)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hn1)
  unfold growthTerm
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (x:=c*d^n) (by positivity) (by positivity),Real.log_mul (x:=c) (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  linarith only [e,f,u]

def rate (B : ℕ → ℝ) (n : ℕ) := Real.log (1+B n)/(n:ℝ)^2

theorem pure_rate {x : ℝ} (_hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    Real.log (growthTerm 1 1 x n)/(n:ℝ)^2 = Real.log x := by
  simp only [growthTerm,one_pow,one_mul,Real.log_pow,Nat.cast_pow]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem block_rate {x : ℝ} (hx : 1 ≤ x) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (upper : ∀ z > x, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ᶠ n in atTop, 1+B n ≤ growthTerm a b z n)
    (lower : 1 < x → ∃ c d a b y : ℝ, 0 < c ∧ 0 < d ∧ 0 < a ∧ 0 < b ∧ 0 < y ∧ y < x ∧
        ∀ᶠ n in atTop, growthTerm c d x n - growthTerm a b y n ≤ B n) :
    Tendsto (rate B) atTop (𝓝 (Real.log x)) := by
  have hxp : 0 < x := by linarith
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    rcases hx.eq_or_lt with h|h
    · rw [← h,Real.log_one] at hr
      exact Eventually.of_forall fun n => hr.trans_le
        (div_nonneg (Real.log_nonneg (by linarith [hB n])) (sq_nonneg _))
    obtain ⟨c,d,a,b,y,hc,hd,ha,hb,hy,hyx,hmain⟩ := lower h
    have hgap : Real.exp r < x := (Real.lt_log_iff_exp_lt hxp).mp hr
    have hc' : 0 < c/2 := by positivity
    filter_upwards [hmain,dominates ha hb hy hc' hd hyx,
      dominates zero_lt_one zero_lt_one (Real.exp_pos r) hc' hd hgap,
      eventually_gt_atTop (0:ℕ)] with n hm he hp hn
    have bound : growthTerm 1 1 (Real.exp r) n < 1+B n := by
      unfold growthTerm at *
      linarith only [hm,he,hp]
    have hlog := Real.log_lt_log (show 0 < growthTerm 1 1 (Real.exp r) n by unfold growthTerm; positivity) bound
    have hrate := div_lt_div_of_pos_right hlog (show (0:ℝ)<(n:ℝ)^2 by positivity)
    rw [pure_rate (Real.exp_pos _) hn,Real.log_exp] at hrate
    exact hrate
  · intro r hr
    obtain ⟨z,hz,hzr⟩ := exists_between ((Real.log_lt_iff_lt_exp hxp).mp hr)
    obtain ⟨a,b,ha,hb,hm⟩ := upper z hz
    filter_upwards [hm,dominates ha hb (hxp.trans hz) zero_lt_one zero_lt_one hzr,
      eventually_gt_atTop (0:ℕ)] with n hn he hp
    have hlog := Real.log_lt_log (show 0 < 1+B n by linarith [hB n]) (hn.trans_lt he)
    have hrate := div_lt_div_of_pos_right hlog (show (0:ℝ)<(n:ℝ)^2 by positivity)
    rw [pure_rate (Real.exp_pos _) hp,Real.log_exp] at hrate
    exact hrate

#print axioms dominates
#print axioms block_rate

end OrbBlock

/-! The paired sign trace argument, §46. -/
noncomputable section
namespace OrbPaired
open Polynomial Matrix
section Trace
variable {R : Type*} [CommRing R]
abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Rank-one form of D diag(u,v) after reducing the sign modulo two. -/
def letter (c d u v : R) : M R := !![c*u,c*v; d*u,d*v]

theorem collapse (c d u v a b : R) :
    letter c d u v * letter c d a b = (c*u+d*v) • letter c d a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [letter, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def word (c d z t : R) (s : List Bool) : M R :=
  (s.map fun b => if b then letter c d z t else letter c d t z).prod

theorem productTrace (c d z t : R) (s : List Bool) (hne : s ≠ []) :
    (word c d z t s).trace = (c*z+d*t)^s.count true * (c*t+d*z)^s.count false := by
  induction s with
  | nil => contradiction
  | cons b l ih =>
    cases l with
    | nil =>
      cases b <;> simp [word,letter,Matrix.trace,Fin.sum_univ_two]
    | cons u l =>
      have h := ih (by simp)
      unfold word at h ⊢
      simp only [List.map_cons,List.prod_cons] at h ⊢
      rw [← mul_assoc]
      cases b <;> cases u <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, collapse, Matrix.smul_mul,
          Matrix.trace_smul,smul_eq_mul] at h ⊢ <;>
        rw [h] <;> simp [pow_succ] <;> ring

/-- Pairing the two coherent labellings eliminates the majority sign. -/
theorem paired (c d z t : R) (s : List Bool) (hne : s ≠ []) :
    let a := c*z+d*t
    let b := c*t+d*z
    let j := min (s.count true) (s.count false)
    (word c d z t s).trace + (word c d t z s).trace =
      (a*b)^j * (a^(s.length-2*j)+b^(s.length-2*j)) := by
  have h : s.count true + s.count false = s.length := by
    clear hne
    induction s with
    | nil => simp
    | cons v l ih =>
      cases v <;> simp <;> omega
  dsimp
  rw [productTrace _ _ _ _ _ hne,productTrace _ _ _ _ _ hne]
  rcases le_total (s.count true) (s.count false) with hl|hl
  · rw [min_eq_left hl]
    generalize s.count true = m at *
    generalize s.count false = n at *
    rw [show n=m+(s.length-2*m) by omega]
    rw [mul_pow,pow_add,pow_add]
    ring
  · rw [min_eq_right hl]
    generalize s.count true = m at *
    generalize s.count false = n at *
    rw [show m=n+(s.length-2*n) by omega,mul_pow,pow_add,pow_add]
    ring
end Trace

#print axioms collapse
#print axioms paired

end OrbPaired

namespace OrbPaired
open Polynomial Matrix
abbrev F := ZMod 2
variable {n : ℕ}

def sample {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial R) :=
  if r = 0 then p.coeff 0 else (taylor 1 p).coeff (2*(r-1))

theorem sample_map {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial ℤ) :
    sample r (p.map (Int.castRingHom R)) = Int.castRingHom R (sample r p) := by
  unfold sample
  split
  · rw [coeff_map]
  · rw [←coeff_map,map_taylor,map_one]

def tests (r : Fin n → ℕ) : Polynomial ℚ →ₗ[ℚ] (Fin n → ℚ) where
  toFun p j := sample (r j) p
  map_add' p q := by
    ext j
    unfold sample
    by_cases h : r j = 0 <;> simp [h]
  map_smul' c p := by
    ext j
    unfold sample
    by_cases h : r j = 0 <;> simp [h]

theorem lift_tests (r : Fin n → ℕ) (P : Fin n → Polynomial ℤ)
    (hzero : ∀ i j, j < i → sample (r j) ((P i).map (Int.castRingHom F)) = 0)
    (hone : ∀ i, sample (r i) ((P i).map (Int.castRingHom F)) = 1) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  let A := Matrix.of fun i j => sample (r j) (P i)
  let B := (Int.castRingHom F).mapMatrix A
  have hu : B.IsUpperTriangular := by
    intro i j h
    exact (sample_map (R := F) (r j) (P i)).symm.trans (hzero i j h)
  have hd : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun i _ => (sample_map (R := F) (r i) (P i)).symm.trans (hone i)
  have ha : A.det ≠ 0 := by
    intro h
    have e := (Int.castRingHom F).map_det A
    rw [h,map_zero] at e
    exact zero_ne_one (e.trans hd)
  have hq : ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using ha
  apply LinearIndependent.of_comp (tests r)
  have e : (tests r) ∘ (fun i => (P i).map (Int.castRingHom ℚ)) =
      ((Int.castRingHom ℚ).mapMatrix A).row := by
    funext i j
    exact sample_map (R := ℚ) (r j) (P i)
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hq

theorem read_factor (g : Polynomial F) (j k : ℕ) :
    sample (k+1) ((1+X^2)^j*g) = if j ≤ k then
      (taylor 1 g).coeff (2*k-2*j) else 0 := by
  have two : (2 : Polynomial F) = 0 := by
    have h : (2 : F) = 0 := by decide
    simpa [map_ofNat] using congrArg (C : F →+* Polynomial F) h
  have hs : taylor 1 (1+X^2 : Polynomial F) = X^2 := by
    rw [map_add,taylor_one,taylor_X_pow,C_1]
    calc
      _ = X^2 + 2*(X+1) := by ring
      _ = _ := by rw [two]; simp
  rw [sample,ite_eq_right (by omega),taylor_mul,taylor_pow,hs,←pow_mul,coeff_X_pow_mul']
  simp

/-- r=0 is reserved for the divided balanced row, if present.
The remaining r are j+1 in order of increasing minority count. -/
theorem minority_independent (r : Fin n → ℕ) (hr : StrictMono r) (P : Fin n → Polynomial ℤ)
    (h : ∀ i, let p := (P i).map (Int.castRingHom F)
      (r i = 0 ∧ p.coeff 0 = 1) ∨
      ∃ j g, r i = j+1 ∧ p = (1+X^2)^j*g ∧ g.eval 1 = 1 ∧ p.coeff 0 = 0) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  apply lift_tests r
  · intro i k hk
    have u := hr hk
    rcases h i with ⟨h0,_⟩|⟨j,g,hj,hp,_,hz⟩
    · omega
    cases e : r k with
    | zero => simpa [sample] using hz
    | succ m =>
      rw [hp,read_factor,ite_eq_right (by omega)]
  · intro i
    rcases h i with ⟨h0,h1⟩|⟨j,g,hj,hp,hg,_⟩
    · simpa [sample,h0] using h1
    · rw [hj,hp,read_factor,ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero,hg]

#print axioms minority_independent
end OrbPaired


namespace OrbBlock
open Filter Topology
/-- A fixed pole configuration and a separated allowed-root region.
The first h entries of a minimizing block suffice. Error allowance includes
both the analytic remainder and arithmetic coefficient replacement. -/
def PoleInput (B : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ (h : ℕ) (ξ ν : Fin h → ℂ) (i : Fin h) (δ a b y : ℝ),
    Function.Injective ξ ∧ ν i ≠ 0 ∧ ‖ξ i‖⁻¹ = x ∧
    0 < δ ∧ 0 < a ∧ 0 < b ∧ 0 < y ∧ y < x ∧
    ∀ᶠ m in atTop, ∃ (z : Fin m → ℂ) (read : ℕ → ℂ),
      (∀ r, δ ≤ ‖ξ i - z r‖) ∧
      (∀ k < h, ‖read (m^2+k)‖ ≤ B m) ∧
      (∀ k < h, ‖read (m^2+k) + poles ξ ν z (m^2+k)‖ ≤ growthTerm a b y m)

def OuterInput (B : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ z > x, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, 1+B n ≤ growthTerm a b z n

theorem rate_of_poles {ρ : ℝ} (hr : 0 < ρ) (hle : ρ ≤ 1) (B : ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (upper : OuterInput B ρ⁻¹)
    (lower : ρ < 1 → PoleInput B ρ⁻¹) :
    Tendsto (rate B) atTop (𝓝 (-Real.log ρ)) := by
  rw [← Real.log_inv]
  refine block_rate ((one_le_inv₀ hr).mpr hle) B hB upper ?_
  intro h
  obtain ⟨d,ξ,ν,i,δ,a,b,y,hξ,hi,hnorm,hδ,ha,hb,hy,gap,hm⟩ :=
    lower ((one_lt_inv₀ hr).mp h)
  obtain ⟨c,hc,cf⟩ := residue_floor hξ ν i hi
  refine ⟨c*ρ⁻¹,δ,a,b,y,by positivity,hδ,ha,hb,hy,gap,?_⟩
  filter_upwards [hm] with m e
  obtain ⟨z,read,sep,hm,he⟩ := e
  have bound := cf z (m^2) δ (B m) (growthTerm a b y m) read hδ.le sep hm he
  rw [hnorm,pow_succ] at bound
  unfold growthTerm at *
  linarith only [bound]

#print axioms rate_of_poles
end OrbBlock

namespace OrbBlock
open Filter Real Topology

/-- Arbitrarily late small blocks at every positive tolerance detect radius one. -/
theorem late_iff {ρ : ℝ} (hr : 0 < ρ) (hle : ρ ≤ 1) (B : ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (h : Tendsto (rate B) atTop (𝓝 (-Real.log ρ))) :
    ρ = 1 ↔ ∀ η : ℝ, 0 < η → ∃ᶠ n : ℕ in atTop, B n ≤ Real.exp (η*(n:ℝ)^2) := by
  constructor
  · intro e η hη
    rw [e,Real.log_one,neg_zero] at h
    apply Eventually.frequently
    filter_upwards [h.eventually (gt_mem_nhds hη),eventually_gt_atTop (0:ℕ)] with n hn hp
    have he := (div_lt_iff₀ (show 0 < (n:ℝ)^2 by positivity)).mp hn
    have hb := (Real.log_lt_iff_lt_exp (show 0 < 1+B n by linarith [hB n])).mp he
    linarith
  · intro late
    by_contra hn
    have pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hr (lt_of_le_of_ne hle hn))
    let η := -Real.log ρ / 3
    have hη : 0 < η := by unfold η; linarith
    have ev := h.eventually (lt_mem_nhds (show 2*η < -Real.log ρ by unfold η; linarith))
    have dom := dominates (show (0:ℝ)<2 by norm_num) zero_lt_one (Real.exp_pos η)
      zero_lt_one zero_lt_one (Real.exp_lt_exp.mpr (show η < 2*η by linarith))
    obtain ⟨n,hsmall,hbig,hgap,hp⟩ :=
      ((late η hη).and_eventually (ev.and (dom.and (eventually_gt_atTop (0:ℕ))))).exists
    have gap : 2*Real.exp (η*(n:ℝ)^2) < Real.exp (2*η*(n:ℝ)^2) := by
      simpa only [growthTerm,one_pow,mul_one,one_mul,← Real.exp_mul_natCast,Nat.cast_pow] using hgap
    have floor : 1 ≤ Real.exp (η*(n:ℝ)^2) := Real.one_le_exp (by positivity)
    have e := (lt_div_iff₀ (show 0 < (n:ℝ)^2 by positivity)).mp hbig
    have q := (Real.lt_log_iff_exp_lt (show 0 < 1+B n by linarith [hB n])).mp e
    linarith

#print axioms late_iff
end OrbBlock

namespace OrbPaired
open Polynomial

/-- The power sums of two roots with sum T and product 1+T² in characteristic 2. -/
def powerSum : ℕ → Polynomial F
  | 0 => 0
  | 1 => X
  | n+2 => X*powerSum (n+1) - (1+X^2)*powerSum n

theorem powerSum_eval (n : ℕ) :
    (powerSum n).eval 0 = 0 ∧ (powerSum (n+1)).eval 0 = 0 ∧
    (powerSum (n+1)).eval 1 = 1 := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have e : (1:F)+1 = 0 := by decide
    rw [show powerSum (n+2) = X*powerSum (n+1) - (1+X^2)*powerSum n by rw [powerSum]]
    simp [ih.1,ih.2.1,ih.2.2,e]

theorem roots {R : Type*} [CommRing R] (φ : Polynomial F →+* R)
    {a b : R} (hs : φ X = a+b) (hp : φ (1+X^2) = a*b) (k : ℕ) :
    φ (powerSum k) = a^k+b^k := by
  have two : (1:R)+1=0 := by
    have e : (1:F)+1=0 := by decide
    simpa using congrArg (φ.comp C) e
  have aux (j : ℕ) :
      φ (powerSum j) = a^j+b^j ∧ φ (powerSum (j+1)) = a^(j+1)+b^(j+1) := by
    induction j with
    | zero => simp [powerSum,two,hs]
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      rw [show powerSum (j+2) = X*powerSum (j+1) - (1+X^2)*powerSum j by rw [powerSum],map_sub,map_mul,map_mul,hs,hp,ih.1,ih.2]
      ring
  exact (aux k).1

theorem word_image {R : Type*} [CommRing R] (φ : Polynomial F →+* R)
    (c d z t : R) (hs : φ X = c*z+d*t+(c*t+d*z))
    (hp : φ (1+X^2) = (c*z+d*t)*(c*t+d*z)) (s : List Bool) (hne : s ≠ []) :
    let j := min (s.count true) (s.count false)
    (word c d z t s).trace + (word c d t z s).trace =
      φ ((1+X^2)^j * powerSum (s.length-2*j)) := by
  rw [paired c d z t s hne]
  dsimp only
  rw [map_mul,map_pow,hp,roots φ hs hp]

/-- A balanced row divided by two has the indicated signed trace at zero. -/
def atZero : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n+2 => -atZero (n+1) - 4*atZero n

theorem odd_atZero (n : ℕ) : ((atZero (n+1) : ℤ) : F) = 1 := by
  have hm : (-1:F) = 1 := by decide
  have h4 : ((4:ℤ):F) = 0 := by decide
  induction n with
  | zero => simp [atZero,hm]
  | succ n ih =>
    rw [show atZero (n+2) = -atZero (n+1) - 4*atZero n by rw [atZero],Int.cast_sub,Int.cast_neg,Int.cast_mul,ih]
    rw [h4,zero_mul,sub_zero,hm]

/-- Sufficient arithmetic data for rational independence. The first branch
handles a divided balanced row. All others use their minority count j. -/
theorem independence {n : ℕ} (r : Fin n → ℕ) (hr : StrictMono r) (P : Fin n → Polynomial ℤ)
    (h : ∀ i, (r i = 0 ∧ ∃ k, (P i).eval 0 = (-1)^(k+2)*atZero (k+1)) ∨
      ∃ j k, r i = j+1 ∧ (P i).map (Int.castRingHom F) =
        (1+X^2)^j * powerSum (k+1)) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  apply minority_independent r hr
  intro i
  rcases h i with ⟨hi,k,hk⟩|⟨j,k,hi,hk⟩
  · refine Or.inl ⟨hi,?_⟩
    rw [coeff_zero_eq_eval_zero,eval_zero_map,hk]
    have hm : (-1:F) = 1 := by decide
    simp [hm,odd_atZero]
  · refine Or.inr ⟨j,powerSum (k+1),hi,hk,(powerSum_eval k).2.2,?_⟩
    rw [hk,coeff_zero_eq_eval_zero,eval_mul,(powerSum_eval k).2.1,mul_zero]

#print axioms word_image
#print axioms odd_atZero
#print axioms independence
end OrbPaired

namespace OrbBlock
open PowerSeries Finset
abbrev Series := PowerSeries ℂ
def filtered (z : ℕ → ℂ) (A : Series) (m k : ℕ) :=
  coeff (k+m) (A * ∏ i ∈ range m, (X - C (z i)))

theorem filtered_step (z : ℕ → ℂ) (A : Series) (m k : ℕ) :
    filtered z A (m+1) k = filtered z A m k - filtered z A m (k+1)*z m := by
  have h (p : Series) (n : ℕ) : coeff (n+1) (p*X) = coeff n p := by simp
  unfold filtered
  rw [prod_range_succ,←mul_assoc,mul_sub,map_sub,coeff_mul_C,
    show k+(m+1)=k+m+1 by omega,h,show k+1+m=k+m+1 by omega]

theorem one_step {a b z : ℂ} {x : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ x) (hz : ‖z‖ ≤ 1) :
    ‖a-b*z‖ ≤ 2*x := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_of_le_one_right (norm_nonneg b) hz]

theorem filtered_bound (z : ℕ → ℂ) (A : Series) (m k : ℕ) (H : ℝ)
    (hz : ∀ i < m, ‖z i‖ ≤ 1) (ha : ∀ i, k ≤ i → i ≤ k+m → ‖coeff i A‖ ≤ H) :
    ‖filtered z A m k‖ ≤ 2^m*H := by
  induction m generalizing k with
  | zero => simpa [filtered] using ha k le_rfl le_rfl
  | succ m ih =>
    rw [filtered_step,pow_succ',mul_assoc]
    apply one_step _ _ (hz m (Nat.lt_succ_self m))
    · exact ih _ (fun i hi => hz i (by omega)) (fun i lo up => ha i lo (by omega))
    · exact ih _ (fun i hi => hz i (by omega)) (fun i lo up => ha i (by omega) (by omega))

/-- Finite mesh and simultaneous data perturbation with the sharp m·2^(m-1)
factor. Only coefficients in the actual band [k,k+m] enter. -/
theorem perturb (z w : ℕ → ℂ) (A B : Series) (m k : ℕ) (H ε δ : ℝ)
    (hz : ∀ i < m, ‖z i‖ ≤ 1) (hw : ∀ i < m, ‖w i‖ ≤ 1)
    (hd : ∀ i < m, ‖w i - z i‖ ≤ δ)
    (ha : ∀ i, k ≤ i → i ≤ k+m → ‖coeff i B‖ ≤ H)
    (he : ∀ i, k ≤ i → i ≤ k+m → ‖coeff i A-coeff i B‖ ≤ ε) :
    ‖filtered z A m k - filtered w B m k‖ ≤ 2^m*(ε + m*H*δ/2) := by
  induction m generalizing k with
  | zero => simpa [filtered] using he k le_rfl le_rfl
  | succ m ih =>
    have hz' : ∀ i < m, ‖z i‖ ≤ 1 := fun i hi => hz i (by omega)
    have hw' : ∀ i < m, ‖w i‖ ≤ 1 := fun i hi => hw i (by omega)
    have hd' : ∀ i < m, ‖w i-z i‖ ≤ δ := fun i hi => hd i (by omega)
    have e₁ := ih k hz' hw' hd' (fun i lo up => ha i lo (by omega))
      (fun i lo up => he i lo (by omega))
    have e₂ := ih (k+1) hz' hw' hd' (fun i lo up => ha i (by omega) (by omega))
      (fun i lo up => he i (by omega) (by omega))
    have v := filtered_bound w B m (k+1) H hw' (fun i lo up => ha i (by omega) (by omega))
    rw [filtered_step,filtered_step]
    have eq (a b c d : ℂ) :
        a-b*z m-(c-d*w m) = (a-c-(b-d)*z m)+d*(w m-z m) := by ring
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,pow_succ]
    push_cast
    have t := one_step e₁ e₂ (hz m (Nat.lt_succ_self m))
    have u := mul_le_mul v (hd m (Nat.lt_succ_self m)) (norm_nonneg _) ((norm_nonneg _).trans v)
    linarith only [t,u]

#print axioms perturb
end OrbBlock


namespace OrbLibrary
open Finset

/-- A nonempty word, represented by a binary concatenation tree. -/
inductive Piece
| C | T | S | cat (p q : Piece)
deriving DecidableEq

open Piece

def width : Piece → ℕ
  | C | T | S => 1
  | cat p q => width p + width q

def weight : Piece → ℤ
  | C => 1
  | T => 0
  | S => -2
  | cat p q => weight p + weight q

/-- Strictly positive internal heights, capped at m.
The two endpoints are checked by the caller. -/
def safe (m x : ℤ) : Piece → Prop
  | C | T | S => True
  | cat p q => safe m x p ∧ 0 < x+weight p ∧ x+weight p ≤ m ∧ safe m (x+weight p) q

theorem forced (p : Piece) : weight p ≤ width p := by
  induction p <;> simp [weight,width]; omega

def spells (H : ℕ) (v : ℤ) (p : Piece) : Prop :=
  weight p = v ∧ width p ≤ H ∧
  ∀ m x : ℤ, 0 ≤ x → x ≤ m → 0 ≤ x+v → x+v ≤ m → safe m x p

theorem posSpell (v : ℕ) : ∃ p, spells (v+1) (↑(v+1 : ℕ)) p := by
  induction v with
  | zero => exact ⟨C,by simp [spells,weight,width,safe]⟩
  | succ v ih =>
    obtain ⟨p,e,h,s⟩ := ih
    refine ⟨cat C p,?_,?_,?_⟩
    · simp [weight,e]; omega
    · simp [width]; omega
    · intro m x h₀ h₁ h₂ h₃
      exact ⟨trivial,by simp [weight]; omega,by simp [weight]; omega,
        s m (x+1) (by omega) (by omega) (by omega) (by omega)⟩

theorem negSpell (v : ℕ) (hv : 2 ≤ v) : ∃ p, spells v (-(v:ℤ)) p := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases he : v=2
    · subst v; exact ⟨S,by simp [spells,weight,width,safe]⟩
    by_cases ho : v=3
    · subst v
      refine ⟨cat S (cat C S),by norm_num [weight],by norm_num [width],?_⟩
      intro m x ha hb hc hd
      simp [safe,weight]; omega
    obtain ⟨p,e,h,s⟩ := ih (v-2) (by omega) (by omega)
    refine ⟨cat S p,?_,?_,?_⟩
    · simp [weight,e]; omega
    · simp [width]; omega
    · intro m x ha hb hc hd
      refine ⟨trivial,?_,?_,s m (x+(-2)) (by omega) (by omega) (by omega) (by omega)⟩ <;>
        simp [weight] <;> omega

theorem spell (H : ℕ) (v : ℤ) (h : 3 ≤ H) (lo : -(H:ℤ) ≤ v) (hi : v ≤ H) (hn : v ≠ -1) :
    ∃ p, spells H v p := by
  rcases lt_trichotomy v 0 with a|a|a
  · obtain ⟨p,e,w,s⟩ := negSpell (-v).toNat (by omega)
    have he : -((-v).toNat : ℤ) = v := by omega
    rw [he] at e s
    exact ⟨p,e,by omega,s⟩
  · subst v; exact ⟨T,rfl,show 1 ≤ H by omega,fun _ _ _ _ _ _ => trivial⟩
  · obtain ⟨p,e,w,s⟩ := posSpell (v.toNat-1)
    have he : ((v.toNat-1+1 : ℕ):ℤ) = v := by omega
    rw [he] at e s
    exact ⟨p,e,by omega,s⟩

/-- One side of the symmetric grid. -/
def grid (H a b : ℕ) : Finset ℤ :=
  ((range b).image fun i => ((i*a : ℕ):ℤ)) ∪
  ((range a).image fun i => ((H-i : ℕ):ℤ))

def weights (H a b : ℕ) := grid H a b ∪ (grid H a b).image (fun i : ℤ => -i)

theorem grid_card (H a b : ℕ) (hb : 0 < b) :
    (weights H a b).card ≤ 2*a + 2*b - 1 := by
  let G := grid H a b
  have cnt : G.card ≤ b+a := by
    unfold G grid
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
      exact card_image_le.trans (by simp)
  have z : 0 ∈ G := mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr hb,by simp⟩)
  let N := G.image (fun i : ℤ => -i)
  have cardN : N.card ≤ G.card := card_image_le
  have ov : 0 < (G ∩ N).card := card_pos.mpr
    ⟨0,mem_inter.mpr ⟨z,mem_image.mpr ⟨0,z,by simp⟩⟩⟩
  have e := card_union_add_card_inter G N
  change (G ∪ N).card ≤ _
  omega

theorem grid_bounds {H a b : ℕ} (ha : 2 ≤ a) (ht : a < H) (hb : (b-1)*a < H)
    {v : ℤ} (hv : v ∈ weights H a b) : -(H:ℤ) ≤ v ∧ v ≤ H ∧ v ≠ -1 := by
  have aux (u : ℤ) (hu : u ∈ grid H a b) : 0 ≤ u ∧ u ≤ H ∧ u ≠ 1 := by
    rcases mem_union.mp hu with g|g
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      have l := mem_range.mp hi
      have e := Nat.mul_le_mul_right a (show i ≤ b-1 by omega)
      by_cases h0 : i=0
      · subst i; simp
      · have h1 := Nat.mul_le_mul_right a (show 1 ≤ i by omega)
        rw [one_mul] at h1
        omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      have l := mem_range.mp hi
      omega
  rcases mem_union.mp hv with g|g
  · have := aux v g; omega
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp g
    have := aux u hu; omega

theorem diffCover {H a b : ℕ} (ha : 2 ≤ a) (ht : a < H) (hb : H ≤ b*a)
    (w : ℕ) (hw : 0 < w) (hu : w ≤ 2*H) :
    ∃ u v : ℤ, u ∈ weights H a b ∧ v ∈ weights H a b ∧ u+v = w := by
  have top (i : ℕ) (hi : i < a) : ((H-i:ℕ):ℤ) ∈ grid H a b :=
    mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have gridPt (i : ℕ) (hi : i < b) : ((i*a:ℕ):ℤ) ∈ grid H a b :=
    mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have hap : 0 < a := by omega
  by_cases h : w ≤ H
  · let q := (H-w)/a
    let r := (H-w)%a
    have eq : r+q*a=H-w := by unfold r q; rw [mul_comm]; exact Nat.mod_add_div _ _
    have hr : r<a := Nat.mod_lt _ hap
    have hq : q<b := by
      by_contra! hq
      have := Nat.mul_le_mul_right a hq
      omega
    exact ⟨_,_,mem_union_left _ (top r hr),
      mem_union_right _ (mem_image.mpr ⟨_,gridPt q hq,rfl⟩),by omega⟩
  · let q := (w-H-1)/a
    let r := (w-H-1)%a
    have eq : r+q*a=w-H-1 := by unfold r q; rw [mul_comm]; exact Nat.mod_add_div _ _
    have hr : r<a := Nat.mod_lt _ hap
    by_cases hq : q+1 < b
    · have e : (q+1)*a=q*a+a := Nat.succ_mul q a
      exact ⟨_,_,mem_union_left _ (top (a-r-1) (by omega)),
        mem_union_left _ (gridPt (q+1) hq),by omega⟩
    · have gg := Nat.mul_le_mul_right a (show b ≤ q+1 by omega)
      rw [Nat.succ_mul] at gg
      exact ⟨_,_,mem_union_left _ (top 0 hap),mem_union_left _ (top (2*H-w) (by omega)),by omega⟩

theorem reflectMem {H a b : ℕ} {u : ℤ} (h : u ∈ weights H a b) : -u ∈ weights H a b := by
  rcases mem_union.mp h with p|p
  · exact mem_union_right _ (mem_image.mpr ⟨u,p,rfl⟩)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp p
  rw [neg_neg]
  exact mem_union_left _ ht

theorem walk {H a b m : ℕ} (ha : 2 ≤ a) (ht : a < H) (hb : H ≤ b*a)
    (hb' : (b-1)*a < H) (mb : m ≤ 2*H) (mh : 2*H ≤ m+1)
    (x y : ℤ) (hx : 0 ≤ x) (hx' : x ≤ m) (hy : 0 ≤ y) (hy' : y ≤ m)
    (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ u v : ℤ, u ∈ weights H a b ∧ v ∈ weights H a b ∧
      x+u+v = y ∧ 0 < x+u ∧ x+u ≤ m := by
  by_cases e : x=y
  · have hp : 0 < b := by
      by_contra! h
      have he : b=0 := by omega
      rw [he,zero_mul] at hb
      omega
    have z : (0:ℤ) ∈ weights H a b := mem_union_left _
      (mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr hp,by simp⟩))
    exact ⟨0,0,z,z,by omega,by omega,by omega⟩
  have rep : ∃ u v : ℤ, u ∈ weights H a b ∧ v ∈ weights H a b ∧ x+u+v=y := by
    by_cases h : x < y
    · obtain ⟨u,v,hu,hv,eq⟩ := diffCover ha ht hb (y-x).toNat (by omega) (by omega)
      exact ⟨u,v,hu,hv,by omega⟩
    · obtain ⟨u,v,hu,hv,eq⟩ := diffCover ha ht hb (x-y).toNat (by omega) (by omega)
      exact ⟨-u,-v,reflectMem hu,reflectMem hv,by omega⟩
  obtain ⟨u,v,hu,hv,eq⟩ := rep
  obtain ⟨ulo,uhi,_⟩ := grid_bounds ha ht hb' hu
  obtain ⟨vlo,vhi,_⟩ := grid_bounds ha ht hb' hv
  by_cases h : 0 < x+u ∧ x+u ≤ m
  · exact ⟨u,v,hu,hv,eq,h⟩
  exact ⟨v,u,hv,hu,by omega,by omega,by omega⟩

def Library (m W peak : ℕ) (D : Finset Piece) :=
  (∀ p ∈ D, width p ≤ W) ∧
  ∀ x y : ℤ, 0 ≤ x → x ≤ m → 0 ≤ y → y ≤ m → (x ≠ 0 ∨ y ≠ 0) →
    ∃ p ∈ D, ∃ q ∈ D, x+weight p+weight q = y ∧ x ≤ peak ∧ y ≤ peak ∧ safe peak x (cat p q)

theorem optimum {m W peak : ℕ} {D : Finset Piece} (hm : 0 < m)
    (hd : Library m W peak D) : (m+1)/2 ≤ W ∧ m ≤ peak := by
  obtain ⟨p,hp,q,hq,e,_,y,_⟩ :=
    hd.2 0 m le_rfl (by omega) (by omega) le_rfl (by omega)
  have wp := hd.1 p hp
  have wq := hd.1 q hq
  have fp := forced p
  have fq := forced q
  omega

/-- ceil(sqrt H) = floor(sqrt (H−1))+1 for positive integral H. -/
theorem minimum_width (m : ℕ) (hm : 5 ≤ m) :
    let H := (m+1)/2
    let a := (H-1).sqrt + 1
    let b := (H-1)/a + 1
    ∃ D : Finset Piece, D.card ≤ 2*a+2*b-1 ∧ Library m H m D := by
  intro H a b
  have hH : 3 ≤ H := by unfold H; omega
  have ha : 2 ≤ a := by
    have h : 1 ≤ (H-1).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold a; omega
  have ht : a < H := by
    have hh : H-1 < (H-1)*(H-1) := by
      have : 2 ≤ H-1 := by omega
      nlinarith
    have hh' := Nat.sqrt_lt.mpr hh
    unfold a; omega
  have hp : 0 < b := Nat.succ_pos _
  have hb : H ≤ b*a ∧ (b-1)*a < H := by
    have e := Nat.mod_add_div (H-1) a
    have r := Nat.mod_lt (H-1) (by omega : 0<a)
    unfold b
    rw [Nat.succ_mul,Nat.add_sub_cancel]
    rw [mul_comm a] at e
    omega
  let G := weights H a b
  have valid (v : ℤ) : ∃ p : Piece, v ∈ G → spells H v p := by
    by_cases hv : v ∈ G
    · obtain ⟨l,u,e⟩ := grid_bounds ha ht hb.2 hv
      obtain ⟨p,hs⟩ := spell H v hH l u e
      exact ⟨p,fun _ => hs⟩
    · exact ⟨T,fun h => (hv h).elim⟩
  choose make hs using valid
  refine ⟨G.image make,card_image_le.trans (grid_card H a b hp),?_,?_⟩
  · intro p h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (hs v hv).2.1
  intro x y hx lx hy ly hne
  obtain ⟨u,v,hu,hv,e,hj,mj⟩ := walk ha ht hb.1 hb.2 (m:=m)
    (by unfold H; omega) (by unfold H; omega) x y hx lx hy ly hne
  obtain ⟨eu,_,su⟩ := hs u hu
  obtain ⟨ev,_,sv⟩ := hs v hv
  refine ⟨make u,mem_image_of_mem _ hu,make v,mem_image_of_mem _ hv,
    by rw [eu,ev,e],lx,ly,?_⟩
  rw [safe,eu]
  exact ⟨su m x hx lx hj.le mj,hj,mj,sv m (x+u) hj.le mj (by omega) (by omega)⟩

#print axioms minimum_width
#print axioms optimum
end OrbLibrary


namespace OrbPaired
open Matrix

def order (A B : M ℂ) (s : List Bool) : M ℂ :=
  (s.map fun b => if b then A else B).prod

theorem opposite (A : M ℂ) (s : List Bool) :
    order A (-A) s = ((-1:ℂ)^(s.count false)) • A^s.length ∧
    order (-A) A s = ((-1:ℂ)^(s.count true)) • A^s.length := by
  induction s with
  | nil => simp [order]
  | cons b l ih =>
    have e (U V : M ℂ) : order U V (b::l) = (if b then U else V)*order U V l := by
      simp [order]
    rw [e,e,ih.1,ih.2]
    cases b <;> simp [pow_succ']

theorem trace_step (A U : M ℂ) :
    (A^2 * U).trace = A.trace * (A*U).trace - A.det*U.trace := by
  simp [sq,Matrix.trace_fin_two, Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem trace_rec (U : M ℂ) (ht : U.trace = -1) (hd : U.det = 4) (n : ℕ) :
    (U^n).trace = (atZero n : ℂ) := by
  have aux (k : ℕ) : (U^k).trace = (atZero k : ℂ) ∧ (U^(k+1)).trace = (atZero (k+1) : ℂ) := by
    induction k with
    | zero => norm_num [atZero,ht,Matrix.trace_one]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      rw [show k+2=2+k by omega,pow_add,trace_step,ht,hd,←pow_succ',ih.2,ih.1,
        show 2+k=k+2 by omega,show atZero (k+2) = -atZero (k+1) - 4*atZero k by rw [atZero]]
      push_cast
      ring
  exact (aux n).1

theorem balanced_zero (A : M ℂ) (ht : (A^2).trace = -1) (hd : (A^2).det = 4)
    (s : List Bool) (q : ℕ) (hp : s.count true = q) (hn : s.count false = q) :
    (-(order A (-A) s).trace - (order (-A) A s).trace)/2 =
      (-1:ℂ)^(q+1) * (atZero q : ℂ) := by
  have hc (l : List Bool) : l.count true + l.count false = l.length := by
    induction l with
    | nil => simp
    | cons v l ih => cases v <;> simp <;> omega
  have hl : s.length = 2*q := by have := hc s; omega
  rw [(opposite A s).1,(opposite A s).2,hp,hn,hl,pow_mul,
    Matrix.trace_smul,trace_rec _ ht hd]
  simp only [smul_eq_mul,pow_succ]
  ring

#print axioms balanced_zero
end OrbPaired

/-! §49. Standalone integration of the real kernel from Reversal and the tariff infimum from Recovery in a private namespace. -/
noncomputable section
namespace OrbLevels
open Polynomial Finset GrandRH.RecursiveBudget
open scoped ENNReal
abbrev Poly := Polynomial ℝ
def pair (p r : Poly) : ℝ :=
  p.sum fun i a => r.sum fun j b => a*b*(1/2 : ℝ)^(i-j+(j-i))
def E (p : Poly) := pair p p

theorem plus (p r s : Poly) : pair (p+r) s = pair p s + pair r s := by
  unfold pair
  rw [Polynomial.sum_add_index _ _ _ (by intro i; simp [Polynomial.sum_def])
    (by intro i x y; simp [Polynomial.sum_def, add_mul, Finset.sum_add_distrib])]


theorem sym (p r : Poly) : pair p r = pair r p := by
  simp only [pair,Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (p.coeff i),add_comm (i-j)]

theorem plusR (p r s : Poly) : pair p (r+s) = pair p r + pair p s := by
  rw [sym, plus, sym r, sym s]

theorem mono (i j : ℕ) (a b : ℝ) :
    pair (monomial i a) (monomial j b) = a*b*(1/2 : ℝ)^(i-j+(j-i)) := by
  unfold pair
  rw [sum_monomial_index _ _ (by simp [Polynomial.sum_def]), sum_monomial_index _ _ (by simp)]

theorem scale (a : ℝ) (p r : Poly) : pair (C a * p) r = a * pair p r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, plus, hp, hq, plus, mul_add]
  | monomial i b =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [plusR, hp, hq, plusR, mul_add]
    | monomial j c => rw [mul_comm (C a), monomial_mul_C,mono,mono]; ring

theorem minus (p r s : Poly) : pair (p-r) s = pair p s - pair r s := by
  rw [show p-r = p + C (-1 : ℝ)*r by simp [sub_eq_add_neg],plus,scale]
  ring

theorem offset (p r : Poly) (n : ℕ) :
    pair (X^n*p) (X^n*r) = pair p r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,plus,hp,hq,plus]
  | monomial i a =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add,plusR,hp,hq,plusR]
    | monomial j b =>
      rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial,
          monomial_mul_monomial,mono,mono]
      simp; omega

theorem cross (p r : Poly) (n : ℕ) (hp : p.natDegree ≤ n) :
    pair p (X^n*r) = p.eval 2 * (1/2 : ℝ)^n * r.eval (1/2) := by
  revert p
  apply Polynomial.induction_with_natDegree_le (fun p =>
    pair p (X^n*r) = p.eval 2 * (1/2 : ℝ)^n * r.eval (1/2)) n
  · simp [pair]
  · intro i a _ hi
    rw [C_mul_X_pow_eq_monomial]
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add,plusR,hp,hq,eval_add,mul_add]
    | monomial j b =>
      rw [eval_monomial,eval_monomial,← monomial_one_right_eq_X_pow,
        monomial_mul_monomial,mono,show i-(n+j)+(n+j-i) = n-i+j by omega,pow_add]
      have hh : (1/2 : ℝ)^(n-i) = 2^i*(1/2 : ℝ)^n := by
        conv => rhs; arg 2; rw [← Nat.add_sub_of_le hi, pow_add]
        rw [← mul_assoc, ← mul_pow]
        norm_num
      rw [hh]
      ring
  · intro p q _ _ hp hq
    rw [plus,hp,hq,eval_add]
    ring

theorem quad (p q : Poly) :
    E (p+q) = E p + E q + 2 * pair p q ∧
    E (p-q) = E p + E q - 2 * pair p q := by
  unfold E
  constructor
  · rw [plus,plusR,plusR,sym q p]; ring
  · rw [minus,sym p (p-q),sym q (p-q),minus,minus,sym q p]; ring

theorem cons (a : ℝ) (p : Poly) :
    E (C a + X*p) = a^2 + a*p.eval (1/2) + E p := by
  have h := cross (C a) p 1 (by simp)
  have g := offset p p 1
  rw [pow_one,eval_C] at h
  rw [pow_one] at g
  rw [(quad _ _).1,h]
  unfold E
  rw [g,← monomial_zero_left,mono]
  norm_num
  ring

theorem e1 : E 1 = 1 := by
  have h := cons 1 0
  simpa [show E 0 = 0 by simp [E,pair]] using h

abbrev Plan (b : ℕ → ℕ) :=
  {w : ∀ i : ℕ, Fin (b i) → ℝ // ∀ i, weight (w i) = 1}

/-- Infimum of the full product-price series, even for divergent bills. -/
theorem optimal_tariffs (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (ω : ℕ → ℝ≥0∞) :
    (⨅ w : Plan b, ∑' j : ℕ, ω j * ENNReal.ofReal (3 * ∏ i ∈ range j, size (w.val i))) =
    ∑' j : ℕ, ω j * ENNReal.ofReal (3 / ∏ i ∈ range j, (b i : ℝ)) := by
  let u : ∀ i : ℕ, Fin (b i) → ℝ := fun i _ => (b i : ℝ)⁻¹
  have hu : ∀ i, weight (u i) = 1 := by
    intro i
    have hn : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    simp [weight,u,hn]
  have hs : ∀ i, size (u i) = (b i : ℝ)⁻¹ := by
    intro i
    have hn : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    simp [size,u]
    field_simp
  apply le_antisymm
  · refine iInf_le_of_le (⟨u,hu⟩ : Plan b) ?_
    simp only [hs, prod_inv_distrib, div_eq_mul_inv, le_refl]
  · refine le_iInf fun w => ?_
    apply CompleteLattice.summable.tsum_le_tsum _ CompleteLattice.summable
    intro j
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, ← prod_inv_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => by positivity) ?_) (by norm_num)
    intro i _
    have hc := capacity (w.val i) (w.property i)
    rw [Fintype.card_fin, mul_comm] at hc
    apply (inv_le_iff_one_le_mul₀ (show 0 < (b i : ℝ) by exact_mod_cast hb i)).mpr
    simpa only [mul_comm] using hc


/-- GU has a zero at 2. This is exactly the coordinate that suppresses
interactions between consecutive blocks in the dyadic kernel. -/
def G : Poly := X - C 2

def scatter {b : ℕ} (w : Fin b → ℝ) (L : ℕ) (s : Finset (Fin b)) : Poly :=
  ∑ i ∈ s, X^(i.val*L) * C (w i)

theorem scatter_degree {b L : ℕ} (w : Fin b → ℝ) (s : Finset (Fin b)) (p : Poly)
    (hp : p.natDegree ≤ L) (k : ℕ) (hk : ∀ i ∈ s, i.val < k) :
    (scatter w L s * p).natDegree ≤ k*L := by
  unfold scatter
  rw [Finset.sum_mul]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [mul_assoc]
  have hd : (C (w i)*p).natDegree ≤ L := natDegree_mul_le.trans (by simp [hp])
  have h := Nat.mul_le_mul_right L (hk i hi)
  rw [Nat.succ_mul] at h
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

theorem scatter_energy {b L : ℕ} (w : Fin b → ℝ) (s : Finset (Fin b)) (p : Poly)
    (hp : p.natDegree ≤ L) (hz : p.eval 2 = 0) :
    E (scatter w L s * p) = (∑ i ∈ s,(w i)^2)*E p := by
  induction s using Finset.induction_on_max with
  | empty => simp [scatter,E,pair]
  | insert a s h ih =>
    have ha : a ∉ s := fun e => lt_irrefl _ (h a e)
    have se : scatter w L (insert a s) * p =
        scatter w L s * p + X^(a.val*L)*(C (w a)*p) := by
      unfold scatter
      rw [sum_insert ha,add_mul,mul_assoc,add_comm]
    have hc : pair (scatter w L s * p) (X^(a.val*L)*(C (w a)*p)) = 0 := by
      rw [cross _ _ _ (scatter_degree w s p hp a.val (fun i hi => h i hi)),eval_mul,hz]
      ring
    have eb : E (X^(a.val*L)*(C (w a)*p)) = (w a)^2*E p := by
      unfold E
      rw [offset,scale,sym,scale]
      ring
    rw [se,(quad _ _).1,hc,eb,ih,sum_insert ha]
    ring

def L (b : ℕ → ℕ) (j : ℕ) := ∏ i ∈ range j, b i
def U {b : ℕ → ℕ} (w : Plan b) : ℕ → Poly
  | 0 => 1
  | j+1 => U w j * scatter (w.val j) (L b j) univ

theorem filtered_level {b : ℕ → ℕ} (w : Plan b) (j : ℕ) :
    (G * U w j).natDegree ≤ L b j ∧
    E (G * U w j) = 3 * ∏ i ∈ range j, size (w.val i) := by
  induction j with
  | zero =>
    have hG : G = C (-2:ℝ)+X*1 := by simp [G,sub_eq_add_neg,add_comm]
    simp only [U,mul_one,L,range_zero,prod_empty]
    constructor
    · exact (natDegree_sub_le _ _).trans (by simp)
    · rw [hG,cons,e1,eval_one]
      norm_num
  | succ j ih =>
    have he : G * U w (j+1) = scatter (w.val j) (L b j) univ * (G * U w j) := by
      rw [U]; ring
    rw [he]
    constructor
    · rw [show L b (j+1) = b j * L b j by unfold L; rw [prod_range_succ,mul_comm]]
      exact scatter_degree _ _ _ ih.1 _ fun i _ => i.isLt
    · have hz : (G * U w j).eval 2 = 0 := by simp [G]
      rw [scatter_energy _ _ _ ih.1 hz,ih.2,prod_range_succ]
      unfold size
      ring

theorem minimum_bill (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (ω : ℕ → ℝ≥0∞) :
    (⨅ w : Plan b, ∑' j : ℕ, ω j * ENNReal.ofReal (E (G * U w j))) =
    ∑' j : ℕ, ω j * ENNReal.ofReal (3 / (L b j : ℝ)) := by
  have he (w : Plan b) (j : ℕ) := (filtered_level w j).2
  simp only [he,L,Nat.cast_prod]
  exact optimal_tariffs b hb ω

#print axioms scatter_energy
#print axioms filtered_level
#print axioms minimum_bill
end OrbLevels

