import LocalOrders31
import EllipseInverse30

/-! Specialization of the common denominator to the two actual ellipse
coefficient functions. No field, zero or receiver hypothesis. -/
noncomputable section
namespace SexticBridge31

open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open LocalOrders31 GaoParity31 S3Windows
open scoped Classical

def kind (p : ℕ) : Kind :=
  if p = 23 then .ramified else
  if coeff false p = 0 then .inert else
  if coeff true p = 2 then .principal else .turn

def val (c : Bool) (k : Kind) : ℤ :=
  match k with
  | .ramified => 1
  | .principal => 2
  | .inert => 0
  | .turn => if c then -1 else 2

theorem prime_entry (c : Bool) {p : ℕ} (hp : p.Prime) :
    coeff c p = (val c (kind p) : ℝ) := by
  by_cases h : p = 23
  · subst p
    simpa [kind,val] using at_ramified c 1
  obtain ⟨g,hg⟩ := regular hp h
  have h₀ := (first_regular hp hg).1
  have h₁ := (first_regular hp hg).2
  have types : ∀ x : G, (parity x = 1 ∧ paint x = -2) ∨
      (parity x = -1 ∧ paint x = 0) ∨ (parity x = 1 ∧ paint x = 1) := by
    simp only [G, Prod.forall]
    decide
  rcases types g with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    rw [a] at h₀ <;> rw [b] at h₁ <;>
    cases c <;> norm_num [kind,h,h₀,h₁,val]

def poly (c : Bool) (k : Kind) : PowerSeries ℤ :=
  if c then GaoParity31.inv k PowerSeries.X else massInv k PowerSeries.X

theorem poly_zero (c : Bool) (k : Kind) : PowerSeries.coeff 0 (poly c k) = 1 := by
  cases c <;> cases k <;>
    simp [poly,GaoParity31.inv,massInv,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem poly_formula (c : Bool) (k : Kind) :
    poly c k = 1 - PowerSeries.C (val c k) * PowerSeries.X +
      PowerSeries.C (val false k - 1) * PowerSeries.X^2 := by
  cases c <;> cases k <;> norm_num [poly,GaoParity31.inv,massInv,val] <;> ring

theorem entry (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((PowerSeries.coeff j (poly c (kind p)) : ℤ) : ℝ) = localInv c p j := by
  rw [poly_formula,map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one,PowerSeries.coeff_X,PowerSeries.coeff_X_pow]
  match j with
  | 0 | 1 | 2 | _ + 3 =>
    simp [localInv,determinant,prime_entry _ hp]

theorem inverse_identity (c : Bool) :
    (↑(euler (fun p => poly c (kind p))) : ArithmeticFunction ℝ) = invCoeff c := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((euler_mult _).intCast) _ (inv_multiplicative c)).mpr
  intro p e hp
  rw [ArithmeticFunction.intCoe_apply,
    euler_pow (P := fun p => poly c (kind p)) (fun q => poly_zero c (kind q)) hp,
    inv_power c hp]
  exact entry c hp e

theorem inverse_product :
    (↑(sexticU kind) : ArithmeticFunction ℝ) = invCoeff false * invCoeff true ^ 2 := by
  rw [← sextic_product, pow_two, ArithmeticFunction.intCoe_mul, ArithmeticFunction.intCoe_mul,pow_two]
  exact congrArg₂ (· * ·) (inverse_identity false)
    (congrArg₂ (· * ·) (inverse_identity true) (inverse_identity true))

theorem actual_inverse :
    (↑(sexticU kind) : ArithmeticFunction ℝ) * (coeff false * coeff true ^ 2) = 1 := by
  rw [inverse_product]
  calc
    _ = (invCoeff false * coeff false) * (invCoeff true * coeff true)^2 := by ring
    _ = _ := by rw [FieldTarget.CylinderThesis.Ellipse.Product.inverse false,
      EllipseInverse30.signed_inverse.1,one_pow,mul_one]

theorem actual_denominator :
    (↑(sexticH kind) : ArithmeticFunction ℝ) = coeff false * coeff true ^ 2 := by
  have h : sexticU kind * sexticH kind = 1 := LocalOrders31.inverse _ _ _
  have hi : (↑(sexticU kind) : ArithmeticFunction ℝ) * ↑(sexticH kind) = 1 := by
    rw [← ArithmeticFunction.intCoe_mul,h,ArithmeticFunction.intCoe_one]
  calc
    _ = ((↑(sexticU kind) : ArithmeticFunction ℝ) * (coeff false * coeff true^2)) *
        ↑(sexticH kind) := by rw [actual_inverse,one_mul]
    _ = ((↑(sexticU kind) : ArithmeticFunction ℝ) * ↑(sexticH kind)) *
        (coeff false * coeff true^2) := by ring
    _ = _ := by rw [hi,one_mul]

def delayed (r : ℕ) : ArithmeticFunction ℝ :=
  (invCoeff false * invCoeff true^2) * (1 - coeff false * coeff true^2)^r

theorem delayed_int (r : ℕ) :
    delayed r = (↑(sexticU kind * (1-sexticH kind)^r) : ArithmeticFunction ℝ) := by
  have h : (↑((1 : DelaySign31.AF)-sexticH kind) : ArithmeticFunction ℝ) =
      1 - coeff false * coeff true^2 := by
    rw [← actual_denominator]
    ext n
    change (((1 : DelaySign31.AF) n - sexticH kind n : ℤ) : ℝ) =
      (1 : ArithmeticFunction ℝ) n - (sexticH kind n : ℝ)
    simp [ArithmeticFunction.one_apply]
  have hp (j : ℕ) :
      (↑((1-sexticH kind)^j) : ArithmeticFunction ℝ) = (1-coeff false * coeff true^2)^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,ArithmeticFunction.intCoe_one]
    | succ j ih => rw [pow_succ,pow_succ,ArithmeticFunction.intCoe_mul,ih,h]
  rw [delayed,ArithmeticFunction.intCoe_mul,inverse_product,hp]

theorem delayed_support (r n : ℕ) (hn : delayed r n ≠ 0) :
    r ≤ weight (fun p => degree (kind p)) n ∧
      ∀ p, degree (kind p) ∣ n.factorization p := by
  rw [delayed_int,ArithmeticFunction.intCoe_apply] at hn
  have h : (sexticU kind * (1-sexticH kind)^r) n ≠ 0 := by
    intro h0
    exact hn (by rw [h0,Int.cast_zero])
  exact ⟨(sextic_exterior kind r).2.2.2 n h,(sextic_exterior kind r).2.2.1 n h⟩

theorem delayed_sign (r n : ℕ) :
    0 ≤ (-1 : ℝ)^(r+2) * delayed (r+2) n := by
  rw [delayed_int,ArithmeticFunction.intCoe_apply]
  have h := (sextic_exterior kind r).2.1 n
  rw [neg_one_pow_eq_ite] at h ⊢
  split_ifs at h ⊢ with he
  · rw [one_mul] at h ⊢
    exact_mod_cast h
  · rw [neg_one_mul] at h ⊢
    rw [← Int.cast_neg]
    exact_mod_cast h

end SexticBridge31

#print axioms SexticBridge31.prime_entry
#print axioms SexticBridge31.poly_formula
#print axioms SexticBridge31.entry
#print axioms SexticBridge31.inverse_identity
#print axioms SexticBridge31.inverse_product
#print axioms SexticBridge31.actual_inverse
#print axioms SexticBridge31.actual_denominator
#print axioms SexticBridge31.delayed_int
#print axioms SexticBridge31.delayed_support
#print axioms SexticBridge31.delayed_sign

