import RowClosure31
import Mathlib.Data.Nat.Factorization.PrimePow

noncomputable section
namespace E31.PairedArea
open Finset FieldTarget.CylinderThesis.Ellipse.Product

def logDer (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩

theorem logDer_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logDer f n = f n * Real.log n := rfl

theorem logDer_product (f g : ArithmeticFunction ℝ) :
    logDer (f*g) = logDer f * g + f * logDer g := by
  ext n
  simp only [logDer_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.add_apply,
    sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun ⟨d,r⟩ h => ?_
  obtain ⟨hd,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*r = n at hd
  subst n
  have hu := (mul_ne_zero_iff.mp hn)
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)]
  ring

theorem logDer_second (u f : ArithmeticFunction ℝ) (h : u*f=1) :
    u * logDer (logDer f) = logDer (u * logDer f) + (u * logDer f)^2 := by
  have e : f * (u * logDer f) = logDer f := by
    rw [← mul_assoc,mul_comm f,h,one_mul]
  have eq := logDer_product f (u * logDer f)
  rw [e] at eq
  rw [eq,mul_add,← mul_assoc u f,h,one_mul]
  ring

def logRow (b : Bool) : ArithmeticFunction ℝ := invCoeff b * logDer (coeff b)

theorem logRow_apply (b : Bool) (n : ℕ) : logRow b n = Λ b n := by
  simp only [logRow,Λ,Scott.EllipseLog.weighted,ArithmeticFunction.mul_apply,
    logDer_apply,mul_assoc]

theorem second_row (b : Bool) (n : ℕ) :
    (∑ z ∈ n.divisorsAntidiagonal,
      invCoeff b z.1 * coeff b z.2 * (Real.log z.2)^2) =
      Real.log n * Λ b n + (logRow b ^ 2) n := by
  have eq := DFunLike.congr_fun (logDer_second _ _ (inverse b)) n
  change (invCoeff b * logDer (logDer (coeff b))) n = (logDer (logRow b) + logRow b ^ 2) n at eq
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.add_apply,logDer_apply,
    logRow_apply,mul_comm (Λ b n)] at eq
  rw [← eq]
  refine sum_congr rfl fun z _ => ?_
  rw [logDer_apply,logDer_apply]
  ring

theorem second_tilt (θ : ℝ) (n : ℕ) :
    M θ n 2 = Real.log n * delta θ n + (logRow false ^ 2) n - θ*(logRow true ^ 2) n := by
  unfold M c
  simp only [sub_mul,mul_assoc θ,sum_sub_distrib,← mul_sum]
  rw [second_row,second_row]
  unfold delta
  ring

theorem second_product (n : ℕ) :
    M 1 n 2 = Real.log n * delta 1 n +
      ((logRow false - logRow true)*(logRow false + logRow true)) n := by
  have he : (logRow false - logRow true)*(logRow false + logRow true) =
      logRow false ^ 2 - logRow true ^ 2 := by ring
  rw [second_tilt,he,sub_eq_add_neg (logRow false ^ 2),ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply]
  ring

theorem logRow_diff (n : ℕ) : (logRow false - logRow true) n = delta 1 n := by
  rw [sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,
    logRow_apply,logRow_apply,delta,one_mul,sub_eq_add_neg]

theorem logRow_plus (n : ℕ) : (logRow false + logRow true) n = delta (-1) n := by
  rw [ArithmeticFunction.add_apply,logRow_apply,logRow_apply,delta]
  ring

theorem second_nonneg (n : ℕ) : 0 ≤ M 1 n 2 := by
  rw [second_product,ArithmeticFunction.mul_apply]
  have hlog : 0 ≤ Real.log n := by
    by_cases h : n = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  refine add_nonneg (mul_nonneg hlog (delta_nonneg 1 (by norm_num) le_rfl _)) ?_
  refine sum_nonneg fun z _ => ?_
  rw [logRow_diff,logRow_plus]
  exact mul_nonneg (delta_nonneg _ (by norm_num) le_rfl _) (delta_nonneg _ (by norm_num) (by norm_num) _)

theorem delta_support (θ : ℝ) {n : ℕ} (h : ¬ IsPrimePow n) : delta θ n = 0 := by
  by_cases hn : 1 < n
  · exact (away_powers θ hn h).1
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with rfl|rfl <;> simp [delta,Λ,Scott.EllipseLog.weighted]

theorem cube_factor {n d r : ℕ} (h : ¬ IsPrimePow n) (hd : IsPrimePow d)
    (hr : IsPrimePow r) (he : d*r = n^3) : ∃ t : ℕ, d = t^3 := by
  obtain ⟨p,i,hp,hi,rfl⟩ := (isPrimePow_nat_iff _).mp hd
  obtain ⟨q,j,hq,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hr
  have hn : p ≠ q := by
    rintro rfl
    apply h
    apply (isPrimePow_pow_iff (show (3:ℕ) ≠ 0 by decide)).mp
    rw [← he,← pow_add]
    exact (isPrimePow_nat_iff _).mpr ⟨p,i+j,hp,by omega,rfl⟩
  have hu := congrArg (fun a : ℕ => a.factorization p) he
  simp only [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply,hp.factorization_pow,hq.factorization_pow,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hn,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hu
  refine ⟨p^(n.factorization p),?_⟩
  rw [← pow_mul]
  congr 1
  omega

theorem second_cube_away_all {n : ℕ} (h : ¬ IsPrimePow n) : M 1 (n^3) 2 = 0 := by
  rw [second_product,cube_delta,sub_self,zero_mul,mul_zero,zero_add,ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun z hz => ?_
  rw [logRow_diff,logRow_plus]
  by_cases hd : IsPrimePow z.1
  · by_cases hr : IsPrimePow z.2
    · obtain ⟨t,ht⟩ := cube_factor h hd hr (Nat.mem_divisorsAntidiagonal.mp hz).1
      rw [ht,cube_delta,sub_self,zero_mul,zero_mul]
    rw [delta_support _ hr,mul_zero]
  rw [delta_support _ hd,zero_mul]

theorem second_cube_away {n : ℕ} (_hn : 1 < n) (h : ¬ IsPrimePow n) :
    M 1 (n^3) 2 = 0 := second_cube_away_all h

#print axioms logDer_product
#print axioms logDer_second
#print axioms logRow_apply
#print axioms second_row
#print axioms second_tilt
#print axioms second_product
#print axioms logRow_diff
#print axioms logRow_plus
#print axioms second_nonneg
#print axioms delta_support
#print axioms cube_factor
#print axioms second_cube_away_all
#print axioms second_cube_away
end E31.PairedArea
