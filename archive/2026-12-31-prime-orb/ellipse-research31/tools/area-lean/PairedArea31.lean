import EllipseInverse30
import PaintPath
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Cast.Field

noncomputable section
namespace E31.PairedArea
open Finset S3Windows
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open Scott.EllipseLog (weighted composite_zero)

def c (θ : ℝ) (d r : ℕ) : ℝ :=
  invCoeff false d * coeff false r - θ * (invCoeff true d * coeff true r)

def M (θ : ℝ) (n k : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal, c θ z.1 z.2 * (Real.log z.2)^k

def Λ (i : Bool) (n : ℕ) := weighted (invCoeff i) (coeff i) n
def delta (θ : ℝ) (n : ℕ) := Λ false n - θ * Λ true n
def det (θ : ℝ) (n : ℕ) := M θ n 0 * M θ n 2 - (M θ n 1)^2

theorem zeroth (θ : ℝ) (n : ℕ) :
    M θ n 0 = (1-θ) * (1 : ArithmeticFunction ℝ) n := by
  unfold M c
  simp only [pow_zero,mul_one,sum_sub_distrib,← mul_sum]
  rw [← ArithmeticFunction.mul_apply, ← ArithmeticFunction.mul_apply,
    inverse, inverse, sub_mul, one_mul]

theorem zero_paired (n : ℕ) : M 1 n 0 = 0 := by simp [zeroth]

theorem first (θ : ℝ) (n : ℕ) : M θ n 1 = delta θ n := by
  unfold M c delta Λ weighted
  simp only [pow_one, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem paired_first (n : ℕ) : M 1 n 1 = Λ false n - Λ true n := by
  simp [first,delta]

theorem det_away (θ : ℝ) {n : ℕ} (hn : n ≠ 1) :
    det θ n = -(delta θ n)^2 := by
  simp [det, zeroth, ArithmeticFunction.one_apply_ne hn, first]

theorem paired (n : ℕ) : det 1 n = -(Λ false n - Λ true n)^2 := by
  simp [det, zero_paired, paired_first]

theorem coprime_zero (θ : ℝ) {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) :
    delta θ (a*b) = 0 := by
  unfold delta Λ
  rw [composite_zero (inv_multiplicative false) (multiplicative false) (inverse false) ha hb hc,
    composite_zero (inv_multiplicative true) (multiplicative true) (inverse true) ha hb hc]
  ring

theorem away_powers (θ : ℝ) {n : ℕ} (hn : 1 < n) (h : ¬IsPrimePow n) :
    delta θ n = 0 ∧ det θ n = 0 := by
  have he : delta θ n = 0 := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => omega
    | prime_pow p j hp hj => exact (h ((isPrimePow_nat_iff _).2 ⟨p,j,hp,hj,rfl⟩)).elim
    | coprime a b ha hb hc _ _ => exact coprime_zero θ ha hb hc
  exact ⟨he,by simp [det_away θ hn.ne',he]⟩

theorem at_23 (θ : ℝ) (k : ℕ) :
    delta θ (23^(k+1)) = (1-θ)*Real.log 23 := by
  unfold delta Λ
  rw [EllipseInverse30.at_23,EllipseInverse30.at_23]
  ring

theorem power_delta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    delta 1 (p^(k+1)) =
      if coeff true p = -1 ∧ ¬3 ∣ k+1 then 3 * Real.log p else 0 := by
  by_cases h : p = 23
  · subst p
    have hr : coeff true 23 = 1 := by simpa using at_ramified true 1
    norm_num [at_23, hr]
  obtain ⟨g,hg⟩ := regular hp h
  unfold delta Λ
  rw [EllipseInverse30.mass_log hp hg, EllipseInverse30.regular_log hp hg,
    (first_regular hp hg).2]
  rcases joint_values g with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
  · simp only [baseAt,he]; norm_num [e,parity,paint]
    <;> ring
  · simp only [baseAt,he]; by_cases hx : 2 ∣ k+1 <;> norm_num [mirrorAt,hx,e,parity,paint] <;> ring
  · simp only [baseAt,he]; by_cases hx : 3 ∣ k+1 <;> norm_num [turnAt,hx,e,parity,paint] <;> ring

theorem power_det {p : ℕ} (hp : p.Prime) (k : ℕ) :
    det 1 (p^(k+1)) =
    if coeff true p = -1 ∧ ¬3 ∣ k+1 then -9 * (Real.log p)^2 else 0 := by
  rw [det_away 1 (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k))), power_delta hp]
  split <;> ring

theorem corrected (p : ℕ) (hp : p.Prime) (k : ℕ) :
    M 1 (p^(k+1)) 1 =
      3/2 * (FieldTarget.CylinderThesis.Ellipse.corrected B p k : ℝ) * Real.log p := by
  rw [paired_first]
  unfold Λ
  rw [(EllipseInverse30.both_corrected hp k).2,(EllipseInverse30.both_corrected hp k).1]
  ring

theorem hit_reading {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    M 1 (p^(k+1)) 1 = (hits (power (byCylinder p) (k+1)) (false,1) : ℝ) * Real.log p := by
  have hh := corrected_histogram hp h k (false,1)
  rw [twiceHistogram,show parity (false,1) = 1 from rfl,show paint (false,1) = 1 from rfl] at hh
  have he := congrArg (fun z : ℤ => (z:ℝ)) hh
  push_cast at he
  rw [corrected p hp]
  congr 1
  linarith

theorem first_nonneg (n : ℕ) : 0 ≤ M 1 n 1 := by
  rw [first]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [delta,Λ,weighted]
  | one => simp [delta,Λ,weighted]
  | prime_pow p j hp hj =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [power_delta hp]
    split
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hp.one_le))
    · exact le_rfl
  | coprime a b ha hb hc _ _ => rw [coprime_zero _ ha hb hc]

theorem recover (n : ℕ) : Real.sqrt (-det 1 n) = M 1 n 1 := by
  rw [det,zero_paired,zero_mul,zero_sub,neg_neg,Real.sqrt_sq (first_nonneg n)]

/-- Use a real moment triangle; the return chord is supplied by loop. -/
def triangle (θ : ℝ) (n : ℕ) : FieldTarget.Spire.Second.Path
  | 0 => (0,0)
  | 1 => (M θ n 0, M θ n 1)
  | _+2 => (M θ n 1, M θ n 2)

theorem quaternion (θ : ℝ) (n : ℕ) :
    (FieldTarget.Spire.Second.loop (triangle θ n) 2).snd.snd.imI = 2 * det θ n := by
  rw [(FieldTarget.Spire.Second.readings _ _).2.2]
  norm_num [PrimeHorn.Planimeter.closedArea,PrimeHorn.Planimeter.edge,triangle,sum_range_succ,det]
  <;> ring

theorem quaternion_recover (n : ℕ) :
    Real.sqrt (-(FieldTarget.Spire.Second.loop (triangle 1 n) 2).snd.snd.imI / 2)
      = Λ false n - Λ true n := by
  rw [quaternion, show -(2 * det 1 n) / 2 = -det 1 n by ring, recover, paired_first]

#print axioms zeroth
#print axioms zero_paired
#print axioms first
#print axioms paired_first
#print axioms det_away
#print axioms paired
#print axioms coprime_zero
#print axioms away_powers
#print axioms at_23
#print axioms power_delta
#print axioms power_det
#print axioms corrected
#print axioms hit_reading
#print axioms first_nonneg
#print axioms recover
#print axioms quaternion
#print axioms quaternion_recover

end E31.PairedArea

