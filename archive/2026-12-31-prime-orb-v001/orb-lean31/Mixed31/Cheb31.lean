import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- ChebSize31/ChebSize31.lean -/
noncomputable section
namespace PrimeOrb.Cheb31
open Polynomial Polynomial.Chebyshev Real Finset

def mean (N : ℕ) (P : ℝ[X]) : ℝ :=
  (∑ j ∈ range N, (P.eval (3+4*cos ((j:ℝ)*π/N)) + P.eval (3-4*cos ((j:ℝ)*π/N)))) / (2*N)
def Cn (N : ℕ) : ℝ := mean N (T ℝ N)

theorem interval (N : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    |(T ℝ N).eval x| ≤ 1 :=
  abs_eval_T_real_le_one _ (abs_le.mpr ⟨hl,hu⟩)

theorem lower (N : ℕ) {x : ℝ} (hx : -1 ≤ x) : -1 ≤ (T ℝ N).eval x := by
  rcases le_total x 1 with h|h
  · exact (abs_le.mp (interval N hx h)).1
  · exact le_trans (by norm_num : (-1:ℝ) ≤ 1) (one_le_eval_T_real _ h)

theorem endpoint (N : ℕ) (hN : 1 ≤ N) :
    (T ℝ N).eval 7 + 1 ≤ (2*(N:ℝ)) * (Cn N + 1) := by
  let f (j : ℕ) := (T ℝ N).eval (3+4*cos ((j:ℝ)*π/N)) +
    (T ℝ N).eval (3-4*cos ((j:ℝ)*π/N))
  have hf (j : ℕ) (_ : j ∈ range N) : 0 ≤ f j + 2 := by
    have ha : -1 ≤ 3+4*cos ((j:ℝ)*π/N) := by linarith [neg_one_le_cos ((j:ℝ)*π/N)]
    have hb : -1 ≤ 3-4*cos ((j:ℝ)*π/N) := by linarith [cos_le_one ((j:ℝ)*π/N)]
    unfold f
    linarith [lower N ha,lower N hb]
  have h0 : (T ℝ N).eval 7 + 1 ≤ f 0 + 2 := by
    have hl := lower N (le_refl (-1:ℝ))
    norm_num [f] at hl ⊢
    linarith
  have hs : f 0 + 2 ≤ ∑ j ∈ range N, (f j + 2) :=
    single_le_sum hf (mem_range.mpr hN)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  apply (h0.trans hs).trans
  change _ ≤ (2*(N:ℝ)) * ((∑ j ∈ range N, f j)/(2*N) + 1)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_add,
    mul_div_cancel₀ _ (by positivity : (2:ℝ)*N ≠ 0)]
  exact le_of_eq (by ring)

theorem step (n : ℕ) : 7 * (T ℝ n).eval 7 ≤ (T ℝ ((n : ℤ)+1)).eval 7 := by
  induction n with
  | zero => norm_num [T_zero,T_one]
  | succ n ih =>
    rw [Nat.cast_succ,add_assoc,show (1:ℤ)+1=2 by norm_num,T_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat]
    linarith [one_le_eval_T_real (n:ℤ) (by norm_num : (1:ℝ) ≤ 7)]

theorem growth (N : ℕ) : (7:ℝ)^N ≤ (T ℝ N).eval 7 := by
  induction N with
  | zero => norm_num [T_zero]
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [step n]

theorem one_lt_Cn (N : ℕ) (hN : 1 ≤ N) : 1 < Cn N := by
  have hg : 1 + 6*(N:ℝ) ≤ (7:ℝ)^N := by
    clear hN
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  by_contra! h
  nlinarith [growth N,endpoint N hN,Nat.cast_nonneg (α := ℝ) N]

#print axioms interval
#print axioms lower
#print axioms endpoint
#print axioms step
#print axioms growth
#print axioms one_lt_Cn
end PrimeOrb.Cheb31
end

/- ChebModes31/ChebModes31.lean -/
noncomputable section
namespace PrimeOrb.Cheb31
open Polynomial Polynomial.Chebyshev Real Finset



lemma expand {N : ℕ} (P : ℝ[X]) (hp : P.degree ≤ N) :
    ∃ b : ℕ → ℝ, ∀ x : ℝ, P.eval (3-4*cos x) =
      ∑ k ∈ range (N+1), b k * cos ((k:ℝ)*x) := by
  let S := chebyshevTSequence ℝ
  let Q : ℝ[X] := C 3 - C 4 * X
  have hq : Q.natDegree ≤ 1 := by unfold Q; compute_degree!
  have h : P.comp Q ∈ degreeLE ℝ N := by
    rw [mem_degreeLE,← natDegree_le_iff_degree_le]
    have h' := natDegree_le_of_degree_le hp
    exact natDegree_comp_le.trans ((Nat.mul_le_mul h' hq).trans (by simp))
  have hs : ∀ i ≤ N, IsUnit (S i).leadingCoeff :=
    fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have he : Set.Iic N = (↑(range (N+1)) : Set ℕ) := by ext i; simp
  rw [← S.span_degreeLE hs,he] at h
  obtain ⟨b,hb⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp h
  refine ⟨b,fun x => ?_⟩
  have eq := congrArg (evalRingHom (cos x)) hb
  rw [map_sum] at eq
  change (∑ i ∈ range (N+1), (evalRingHom (cos x)) (b i • T ℝ (i:ℤ))) = _ at eq
  simpa [eval_comp,Q,smul_eq_C_mul,T_real_cos] using eq.symm

set_option maxHeartbeats 900000
lemma grid_zero {N k : ℕ} (hn : 0<N) (hk : 0<k) (hle : k ≤ N) :
    ∑ j ∈ range (N+N), cos ((k:ℝ)*((j:ℝ)*π/N)) = 0 := by
  let a := (k:ℝ)*π/N
  have hp : 0<a := by unfold a; positivity
  have hle' : a ≤ π := by
    unfold a
    rw [div_le_iff₀ (by positivity),mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) pi_pos.le
  have hs : 0<sin (a/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have he : ((N+N:ℕ):ℝ)*a/2=k*π := by
    unfold a
    push_cast
    field_simp
    ring
  apply mul_left_cancel₀ hs.ne'
  have e := Real.sin_mul_sum_cos (N+N) a 0
  rw [he,Real.sin_nat_mul_pi,zero_mul] at e
  rw [mul_zero,← e]
  apply congrArg (fun b : ℝ => sin (a/2)*b)
  refine sum_congr rfl ?_
  intro j _
  apply congrArg cos
  unfold a
  ring

lemma grid_mean {N : ℕ} (hn : 0<N) (P : ℝ[X]) :
    mean N P = (∑ j ∈ range (N+N), P.eval (3-4*cos ((j:ℝ)*π/N)))/(2*N) := by
  unfold mean
  rw [sum_range_add,← sum_add_distrib]
  apply congrArg (fun b : ℝ => b/(2*N))
  refine sum_congr rfl ?_
  intro j _
  have e : ((N+j:ℕ):ℝ)*π/N=j*π/N+π := by
    push_cast
    field_simp
    ring
  rw [e,cos_add_pi,mul_neg,sub_neg_eq_add,add_comm]

theorem modes {N : ℕ} (hn : 0 < N) (P : ℝ[X]) (hp : P.degree ≤ N) :
    ∃ a : ℕ → ℝ, ∀ x : ℝ, P.eval (3 - 4 * cos x) =
      mean N P + ∑ k ∈ Finset.range N, a k * cos (((k:ℝ)+1)*x) := by
  obtain ⟨b,hb⟩ := expand P hp
  have e : mean N P=b 0 := by
    rw [grid_mean hn]
    simp_rw [hb]
    rw [sum_comm,sum_range_succ']
    have h : (∑ k ∈ range N, ∑ j ∈ range (N+N),
        b (k+1)*cos (((k+1:ℕ):ℝ)*((j:ℝ)*π/N)))=0 := by
      apply sum_eq_zero
      intro k hk
      rw [← mul_sum,grid_zero hn (Nat.succ_pos k) (mem_range.mp hk),mul_zero]
    rw [h,zero_add]
    simp only [Nat.cast_zero,zero_mul,cos_zero,mul_one,sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
    field_simp
    <;> ring
  refine ⟨fun k => b (k+1),fun x => ?_⟩
  rw [hb,e,sum_range_succ',add_comm]
  simp

#print axioms expand
#print axioms grid_zero
#print axioms grid_mean
#print axioms modes

end PrimeOrb.Cheb31

/- Mixed31/Cheb.lean.in -/
noncomputable section
namespace PrimeOrb.Cheb31
open Polynomial Polynomial.Chebyshev Real Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def Lb (n i : ℕ) := Lagrange.basis (range (n+1)) (node n) i
def weight (n i : ℕ) := mean n (Lb n i)
def num (n i : ℕ) (x : ℝ) := ∏ j ∈ (range (n+1)).erase i, (x-node n j)

theorem eval_Lb (n i : ℕ) (x : ℝ) :
    (Lb n i).eval x = (num n i (node n i))⁻¹ * num n i x := by
  unfold Lb Lagrange.basis Lagrange.basisDivisor num
  simp only [eval_prod,eval_mul,eval_sub,eval_X,eval_C,prod_mul_distrib,prod_inv_distrib]

theorem positive_pair (n i : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    0 < num n i (3+u) + num n i (3-u) := by
  let s := (range (n+1)).erase i
  have f (j : ℕ) : node n j ≤ 1 := node_mem_Icc.2
  by_cases he : u=0
  · rw [he,add_zero,sub_zero]
    have h : 0 < num n i 3 := prod_pos (fun j _ => by linarith [f j])
    exact add_pos h h
  have hu' := lt_of_le_of_ne hu (Ne.symm he)
  by_cases h : s.Nonempty
  · have hp : |num n i (3-u)| < num n i (3+u) := by
      unfold num
      rw [Finset.abs_prod]
      by_cases hz : ∃ j ∈ s, 3-u-node n j = 0
      · obtain ⟨j,hj,hz⟩ := hz
        rw [prod_eq_zero hj (by simpa only [hz,abs_zero])]
        exact prod_pos (fun j _ => by linarith [f j])
      push Not at hz
      exact prod_lt_prod_of_nonempty₀ (fun j hj => abs_pos.mpr (hz j hj))
        (fun j _ => abs_lt.mpr ⟨by linarith [f j],by linarith⟩) h
    linarith [neg_abs_le (num n i (3-u))]
  · have hem : s=∅ := not_nonempty_iff_eq_empty.mp h
    change 0 < (∏ j ∈ s, (3+u-node n j)) + ∏ j ∈ s, (3-u-node n j)
    rw [hem]; norm_num

theorem sign {n : ℕ} (hn : 0<n) (i : ℕ) (hi : i≤n) :
    0 < (-1)^i * weight n i := by
  have hd : 0 < (-1)^i * (num n i (node n i))⁻¹ := by
    have he : 0 < ((-1)^i * num n i (node n i))⁻¹ := inv_pos.mpr (zero_lt_prod_node_sub_node hi)
    simpa [mul_inv_rev,mul_comm,← inv_pow] using he
  unfold weight mean
  rw [← mul_div_assoc,mul_sum]
  refine div_pos (sum_pos (fun j _ => ?_) (nonempty_range_iff.mpr hn.ne')) (by positivity)
  have h : ∀ u : ℝ, 0 < num n i (3+u) + num n i (3-u) := by
    intro u
    rcases le_total 0 u with ha|ha
    · exact positive_pair n i u ha
    · have hu := positive_pair n i (-u) (by linarith)
      rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm] at hu
      exact hu
  rw [eval_Lb,eval_Lb,← mul_add,← mul_assoc]
  exact mul_pos hd (h _)

theorem interpolate {n : ℕ} (P : ℝ[X]) (hp : P.degree ≤ n) :
    mean n P = sumNodes n (weight n) P := by
  have ht : P.degree < (range (n+1)).card := by
    rw [card_range]; exact hp.trans_lt (by norm_cast; omega)
  have he (x : ℝ) : P.eval x =
      ∑ i ∈ Iic n, P.eval (node n i)*(Lb n i).eval x := by
    conv_lhs => rw [Lagrange.eq_interpolate (strictAntiOn_node n).injOn ht]
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,Lb,Nat.range_succ_eq_Iic]
  unfold mean
  have pair (x y : ℝ) : P.eval x + P.eval y =
      ∑ i ∈ Iic n, (P.eval (node n i) * (Lb n i).eval x + P.eval (node n i) * (Lb n i).eval y) := by
    rw [he x,he y,← sum_add_distrib]
  conv_lhs => enter [1,2,j]; rw [pair]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  unfold sumNodes weight mean
  refine sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv,← mul_div_assoc,mul_sum]
  simp_rw [mul_add]

theorem Tdegree (n : ℕ) : (T ℝ n).degree ≤ n := by
  rw [degree_T,Int.natAbs_natCast]

theorem best {n : ℕ} (hn : 0<n) (P : ℝ[X]) (hp : P.degree ≤ n)
    (hb : ∀ x ∈ Set.Icc (-1) 1, |P.eval x| ≤ 1) :
    mean n P ≤ Cn n ∧ (mean n P = Cn n ↔ P = T ℝ n) := by
  unfold Cn
  rw [interpolate P hp,interpolate _ (Tdegree n)]
  exact ⟨sumNodes_le_sumNodes_T (fun i hi => (sign hn i hi).le) hb,
      sumNodes_eq_sumNodes_T_iff (sign hn) hp hb⟩

def eps (n : ℕ) := 2/(Cn n-1)
def H (n : ℕ) (x : ℝ) := (Cn n - (T ℝ n).eval (3-4*cos x))/(Cn n-1)

theorem majorant {n : ℕ} (hn : 0<n) {x : ℝ} (hx : |x| ≤ π/3) :
    1 ≤ H n x ∧ H n x ≤ 1+eps n := by
  have hc := one_lt_Cn n hn
  have hd := sub_pos.mpr hc
  have he : 1/2 ≤ cos x := by
    rw [← cos_pi_div_three,← cos_abs x]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hx
  have hb := abs_le.mp (interval n (by linarith [cos_le_one x] : -1 ≤ 3-4*cos x) (by linarith))
  unfold H eps
  constructor
  · rw [le_div_iff₀ hd]
    linarith [hb.2]
  · rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
    linarith [hb.1]

theorem no_constant {n : ℕ} (hn : 0<n) :
    ∃ a : ℕ → ℝ, ∀ x : ℝ, H n x =
      ∑ k ∈ range n, a k * cos (((k:ℝ)+1)*x) := by
  obtain ⟨a,ha⟩ := modes hn _ (Tdegree n)
  refine ⟨fun k => -a k/(Cn n-1), fun x => ?_⟩
  rw [H,ha,show mean n (T ℝ n) = Cn n from rfl]
  rw [sub_add_cancel_left,div_eq_mul_inv,neg_mul,Finset.sum_mul,← sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem optimal {n : ℕ} (hn : 0<n) (P : ℝ[X]) (hp : P.degree ≤ n)
    (h0 : mean n P = 0) (e : ℝ)
    (hb : ∀ x ∈ Set.Icc (-1) 1, 1 ≤ P.eval x ∧ P.eval x ≤ 1+e) :
    eps n ≤ e := by
  have h1 : mean n (1:ℝ[X])=1 := by
    simp only [mean,eval_one,sum_const,card_range,nsmul_eq_mul]
    field_simp
    <;> ring
  have he : (1+e/2)*mean n (1:ℝ[X]) - e/2*mean n (T ℝ n) ≤ mean n P := by
    rw [interpolate 1 (by simp),interpolate _ (Tdegree n),interpolate P hp]
    unfold sumNodes
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [eval_one,eval_T_real_node hi,one_mul]
    have hw := sign hn i (mem_Iic.mp hi)
    obtain ⟨ha,hb'⟩ := hb _ (node_mem_Icc (n:=n) (i:=i))
    rcases neg_one_pow_eq_or ℝ i with hu|hu
    · rw [hu,one_mul] at hw ⊢
      nlinarith only [mul_le_mul_of_nonneg_right ha hw.le]
    · rw [hu,neg_one_mul] at hw ⊢
      nlinarith only [mul_le_mul_of_nonpos_right hb' (neg_pos.mp hw).le]
  rw [h0,h1] at he
  unfold eps
  rw [div_le_iff₀ (sub_pos.mpr (one_lt_Cn n hn))]
  unfold Cn
  linarith

/-- An upper estimate spends only the known baseline. -/
theorem read {M D Q S e W V : ℝ} (hM : M ≤ W)
    (hV : V ≤ (1+e)*D) (he : S=W-V) :
    M-Q ≤ S+e*D-(Q-D) := by linarith

/-- No estimate on the total positive prime mass is needed. -/
theorem signed {n : ℕ} (hn : 0<n) {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, |x i| ≤ π/3)
    {V D Q Y : ℝ} (hV : V ≤ (1+eps n)*D)
    (hY : (∑ i ∈ s, w i*H n (x i))-V < Y-eps n*D+(Q-D)) :
    (∑ i ∈ s, w i) - Q < Y := by
  have hm : (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i*H n (x i) :=
    sum_le_sum (fun i hi => le_mul_of_one_le_right (hw i hi) (majorant hn (hx i hi)).1)
  linarith

#print axioms signed
#print axioms positive_pair
#print axioms sign
#print axioms interpolate
#print axioms best
#print axioms majorant
#print axioms no_constant
#print axioms optimal
#print axioms read
end PrimeOrb.Cheb31
end
