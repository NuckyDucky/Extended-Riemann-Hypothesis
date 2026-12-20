import EllipseProduct

/-!
The same determinant works for the two readings, including the ramified
factor at 23. Its value at a prime is the first mass coefficient minus one.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows ArithmeticFunction

def determinant (p : ℕ) := coeff false p - 1

theorem regular {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    ∃ g, Rule (p:ℤ) g := by
  apply exists_rule (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos)
  intro hd
  have h' : p ∣ 23 := by exact_mod_cast hd
  exact h ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp h' |>.resolve_left hp.ne_one)

theorem at_regular {p : ℕ} {g : G} (hp : p.Prime) (h : Rule (p:ℤ) g) (j : ℕ) :
    coeff false (p^j) = heightAt g j ∧ coeff true (p^j) = traceAt g j := by
  have hr := rays_one (Nat.prime_iff_prime_int.mp hp) h j
  simp only [coeff_at _ (pow_ne_zero j hp.ne_zero),raw,Bool.false_eq_true,ite_false,
    ite_true,Nat.cast_pow,hr.1,hr.2]
  push_cast
  constructor <;> ring

theorem first_regular {p : ℕ} {g : G} (hp : p.Prime) (h : Rule (p:ℤ) g) :
    coeff false p = 1 + (parity g : ℝ) ∧ coeff true p = -(paint g : ℝ) := by
  simpa only [pow_one,(trace_init g).2,(height_init g).2,Int.cast_add,Int.cast_one,
    Int.cast_neg] using at_regular hp h 1

theorem at_ramified (c : Bool) (j : ℕ) : coeff c (23^j) = 1 := by
  have h : raw c (23^j) = 2 := by simpa [initial] using ramified c j 1
  rw [coeff_at _ (by positivity),Nat.cast_pow]
  norm_num [h]

theorem recurrence (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    coeff c (p^(j+2)) =
      coeff c p * coeff c (p^(j+1)) - determinant p * coeff c (p^j) := by
  unfold determinant
  by_cases he : p = 23
  · subst p
    have hu (a : Bool) : coeff a 23 = 1 := by simpa using at_ramified a 1
    rw [hu,hu,at_ramified,at_ramified,at_ramified]
    norm_num
  obtain ⟨g,hg⟩ := regular hp he
  have h := at_regular hp hg
  have h1 := first_regular hp hg
  cases c
  · rw [(h _).1,(h _).1,(h _).1,h1.1,height_rec]
    push_cast
    ring
  · rw [(h _).2,(h _).2,(h _).2,h1.1,h1.2,trace_rec]
    push_cast
    ring

def localInv (c : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -coeff c p
  | 2 => determinant p
  | _ + 3 => 0

def invCoeff (c : Bool) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else d.factorization.prod (localInv c), by simp⟩

theorem inv_at (c : Bool) {d : ℕ} (hd : d ≠ 0) :
    invCoeff c d = d.factorization.prod (localInv c) := ite_eq_right hd

theorem inv_power (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    invCoeff c (p^j) = localInv c p j := by
  rw [inv_at _ (pow_ne_zero _ hp.ne_zero),hp.factorization_pow]
  exact Finsupp.prod_single_index (by rfl)

theorem inv_multiplicative (c : Bool) : (invCoeff c).IsMultiplicative := by
  constructor
  · simp [inv_at _ one_ne_zero]
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [inv_at _ (mul_ne_zero ha hb),inv_at _ ha,inv_at _ hb,
    Nat.factorization_mul_of_coprime hab,Finsupp.prod_add_index_of_disjoint]
  exact hab.disjoint_primeFactors

theorem eval_pow {p : ℕ} (hp : p.Prime) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    (f * g) (p^j) = ∑ i ∈ Finset.range (j+1), f (p^i) * g (p^(j-i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d k => f d * g k),Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd : p^j / p^i = p^(j-i) := by
    conv_lhs => lhs; rw [← Nat.add_sub_of_le hij,pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
  rw [hd]

theorem inverse (c : Bool) : invCoeff c * coeff c = 1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((inv_multiplicative c).mul (multiplicative c)) _ isMultiplicative_one).mpr
  intro p j hp
  rw [eval_pow hp]
  simp only [inv_power c hp]
  match j with
  | 0 => simp [localInv,coeff_unit]
  | 1 =>
    rw [one_apply_ne (by simpa using hp.ne_one : p^1 ≠ 1)]
    simp [Finset.sum_range_succ,localInv,coeff_unit]
  | j+2 =>
    rw [one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))),
      Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [localInv,zero_mul,Finset.sum_const_zero,Nat.add_sub_cancel,
      show j+2-1 = j+1 by omega,Nat.sub_zero]
    rw [recurrence c hp j]
    ring

#print axioms at_regular
#print axioms at_ramified
#print axioms recurrence
#print axioms inv_power
#print axioms inv_multiplicative
#print axioms eval_pow
#print axioms inverse
end FieldTarget.CylinderThesis.Ellipse.Product
