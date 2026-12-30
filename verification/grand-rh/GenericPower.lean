import CatalogueMap

/-! An actual local Euler polynomial gives every entry of the reversible
prime-power cylinder. Local degrees may vary, and zero roots are allowed. -/
noncomputable section
namespace GrandRH.EulerFactor
open PowerSeries Finset PrimeSupport
abbrev PS := PowerSeries ℂ

def factor (α : ℂ) : PS := 1 - C α * X
def terms (α : ℂ) : PS := mk (fun n => α^n) - 1

theorem shift (p : PS) (n : ℕ) : coeff (n+1) (p*X) = coeff n p := by
  simp

theorem term_inverse (α : ℂ) : factor α * (terms α+1) = 1 := by
  simp only [terms,sub_add_cancel, factor, sub_mul,one_mul]
  rw [mul_right_comm]
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [map_sub, coeff_mk,shift,coeff_C_mul,coeff_mk,coeff_one,ite_eq_right (by omega)]
    ring

theorem deriv_factor (α : ℂ) :
    (derivative (factor α)) * X = -(factor α * terms α) := by
  have h := term_inverse α
  rw [mul_add,mul_one] at h
  have h₁ : factor α * terms α = C α * X := by
    unfold factor at *
    linear_combination h
  rw [h₁,factor,map_sub,derivative_one,derivative_C_mul_X]
  ring

variable {ι : Type*} (s : Finset ι) (α : ι → ℂ)

theorem deriv_product :
    derivative (∏ i ∈ s, factor (α i)) * X =
      -((∏ i ∈ s, factor (α i)) * ∑ i ∈ s, terms (α i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination
      (factor (α i)) * ih + (∏ j ∈ s, factor (α j)) * deriv_factor (α i)

def localA (a : AF) (p : ℕ) : PS := mk fun r => a (p^r)
def localC (a : AF) (p : ℕ) : PS := mk fun r => channel a (p^r)

/-- The local identity before choosing any roots, proved by finite
convolution at each prime power. -/
theorem log_identity {a : AF} (h : a 1 = 1) {p : ℕ} (hp : p.Prime) :
    localC a p * localA a p = C (Complex.log p) * (derivative (localA a p) * X) := by
  ext n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (localC a p) * coeff j (localA a p))]
  simp only [localA,localC,coeff_mk]
  have he := local_rule h hp n
  simp_rw [mul_comm (channel a (p^_))]
  rw [he,coeff_C_mul]
  cases n with
  | zero =>
    simp
  | succ k =>
    rw [shift,coeff_derivative,coeff_mk]
    push_cast
    ring

theorem deriv_local {A : PS} (h : A * (∏ i ∈ s, factor (α i)) = 1) :
    derivative A * X = A * ∑ i ∈ s, terms (α i) := by
  let B := ∏ i ∈ s, factor (α i)
  have hn : B ≠ 0 := right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have h₁ := congrArg (fun u : PS => derivative u) h
  change derivative (A*B) = derivative (1:PS) at h₁
  rw [Derivation.leibniz,derivative_one] at h₁
  simp only [smul_eq_mul] at h₁
  have h₂ : derivative B * X = -(B * ∑ i ∈ s, terms (α i)) := deriv_product s α
  apply mul_right_cancel₀ hn
  linear_combination X * h₁ - A * h₂

theorem power_read {a : AF} (ha : a 1 = 1) {p : ℕ} (hp : p.Prime)
    (h : localA a p * (∏ i ∈ s, factor (α i)) = 1) (k : ℕ) :
    channel a (p^(k+1)) = Complex.log p * ∑ i ∈ s, (α i)^(k+1) := by
  have hn : localA a p ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have h₁ : localC a p = C (Complex.log p) * ∑ i ∈ s, terms (α i) := by
    apply mul_right_cancel₀ hn
    rw [log_identity ha hp,deriv_local s α h]
    ring
  have h₂ := congrArg (fun u : PS => coeff (k+1) u) h₁
  simp only [localC,coeff_mk,coeff_C_mul,map_sum] at h₂
  simpa only [terms,map_sub,coeff_mk,coeff_one,Nat.succ_ne_zero,ite_false,sub_zero] using h₂

theorem slots_at {d : ℕ} (f : Standard d) (h : f.Euler)
    (p : Nat.Primes) (k : ℕ)
    (he : localA (f.input h).val p * (∏ i ∈ s, factor (α i)) = 1) :
    f.slots h (p,k) = Complex.log p * ∑ i ∈ s, (α i)^(k+1) :=
  power_read s α (f.input h).property.1 p.property he k

#print axioms shift
#print axioms term_inverse
#print axioms deriv_factor
#print axioms deriv_product
#print axioms log_identity
#print axioms deriv_local
#print axioms power_read
#print axioms slots_at
end GrandRH.EulerFactor
