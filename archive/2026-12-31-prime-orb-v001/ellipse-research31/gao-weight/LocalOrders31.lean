import DelaySign31
import GaoParity31
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Polynomial.Coeff

/-! Explicit inverse, sign and valuation support for the common denominator.
Here f is the positive residue degree, g the local multiplicity. -/
noncomputable section
namespace LocalOrders31
open DelaySign31 PowerSeries

def euler (P : ℕ → PowerSeries ℤ) : AF :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun p e => coeff e (P p)), by simp⟩

theorem euler_mult (P : ℕ → PowerSeries ℤ) : (euler P).IsMultiplicative := by
  constructor
  · simp [euler]
  · intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    change (if a*b = 0 then _ else _) = (if a = 0 then _ else _) * (if b = 0 then _ else _)
    rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
      Nat.factorization_mul_of_coprime hab, Finsupp.prod_add_index_of_disjoint]
    exact hab.disjoint_primeFactors

theorem euler_pow {P : ℕ → PowerSeries ℤ} (h : ∀ p, coeff 0 (P p) = 1)
    {p : ℕ} (hp : p.Prime) (e : ℕ) : euler P (p^e) = coeff e (P p) := by
  change (if p^e = 0 then _ else _) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (h p)

theorem euler_inverse {P Q : ℕ → PowerSeries ℤ} (hP : ∀ p, coeff 0 (P p) = 1)
    (hQ : ∀ p, coeff 0 (Q p) = 1) (hinv : ∀ p, P p * Q p = 1) :
    euler P * euler Q = 1 := by
  have h := (euler_mult P).mul (euler_mult Q)
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [h.map_one,ArithmeticFunction.one_one]
  | coprime a b ha hb hab ia ib =>
    rw [h.map_mul_of_coprime hab, ia, ib, ArithmeticFunction.one_apply_ne (by omega : a ≠ 1),
      zero_mul, ArithmeticFunction.one_apply_ne ((one_lt_mul_of_lt_of_le ha hb.le).ne' : a*b ≠ 1)]
  | prime_pow p e hp he =>
    have hne : p^e ≠ 1 := (one_lt_pow₀ hp.one_lt he.ne').ne'
    rw [ArithmeticFunction.one_apply_ne hne]
    have H := congrArg (coeff e) (hinv p)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
        ite_eq_right he.ne'] at H
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun x y => euler P x * euler Q y), Nat.sum_divisors_prime_pow hp, ← H]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hp.pos,
      euler_pow hP hp, euler_pow hQ hp]

theorem coeff_minus (g k : ℕ) :
    coeff k ((1-X : PowerSeries ℤ)^g) = (-1 : ℤ)^k * g.choose k := by
  have a : (1+X : PowerSeries ℤ)^g =
      (((1 : Polynomial ℤ) + Polynomial.X)^g).toPowerSeries := by simp
  have b : rescale (-1 : ℤ) ((1+X)^g) = (1-X)^g := by
    rw [map_pow,map_add,map_one,rescale_neg_one_X,sub_eq_add_neg]
  rw [← b,coeff_rescale,a,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem coeff_positive (g k : ℕ) :
    coeff k (invOneSubPow ℤ g).val = (g.multichoose k : ℤ) := by
  cases g with
  | zero => cases k <;> simp [invOneSubPow_zero, coeff_one]
  | succ d =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.multichoose_eq,
      Nat.choose_symm_add, show d+1+k-1=d+k by omega]

variable (f g : ℕ → ℕ) (hf : ∀ p, f p ≠ 0)

def localH (p : ℕ) : PowerSeries ℤ :=
  expand (f p) (hf p) (invOneSubPow ℤ (g p)).val

def localU (p : ℕ) : PowerSeries ℤ :=
  expand (f p) (hf p) ((1-X)^(g p))

def H : AF := euler (localH f g hf)
def U : AF := euler (localU f g hf)

theorem H_unit (p : ℕ) : coeff 0 (localH f g hf p) = 1 := by
  simpa [localH,coeff_zero_eq_constantCoeff_apply] using coeff_positive (g p) 0

theorem U_unit (p : ℕ) : coeff 0 (localU f g hf p) = 1 := by
  simp [localU,coeff_zero_eq_constantCoeff_apply,zero_pow (hf p)]

theorem inverse : U f g hf * H f g hf = 1 := by
  apply euler_inverse (U_unit f g hf) (H_unit f g hf)
  intro p
  rw [localU,localH,← map_mul,← invOneSubPow_inv_eq_one_sub_pow]
  exact (congrArg (expand (f p) (hf p)) (invOneSubPow ℤ (g p)).inv_val).trans (map_one _)

theorem prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    H f g hf (p^(f p*k)) = ((g p).multichoose k : ℤ) ∧
    U f g hf (p^(f p*k)) = (-1 : ℤ)^k * (g p).choose k := by
  unfold H U
  rw [euler_pow (H_unit f g hf) hp, euler_pow (U_unit f g hf) hp,
    localH,localU, coeff_expand_mul, coeff_expand_mul]
  exact ⟨coeff_positive _ _,coeff_minus _ _⟩

theorem excluded {p e : ℕ} (hp : p.Prime) (h : ¬f p ∣ e) :
    H f g hf (p^e) = 0 ∧ U f g hf (p^e) = 0 := by
  unfold H U
  rw [euler_pow (H_unit f g hf) hp,euler_pow (U_unit f g hf) hp,localH,localU]
  exact ⟨coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h⟩

theorem table : EulerTable (H f g hf) (U f g hf) := by
  intro p e hp _
  by_cases hd : f p ∣ e
  · obtain ⟨k,rfl⟩ := hd
    exact Or.inr ⟨g p,k,prime_power f g hf hp k⟩
  · exact Or.inl (excluded f g hf hp hd)

theorem sign (r n : ℕ) :
    0 ≤ ((-1 : AF)^(r+2) * (U f g hf * (1-H f g hf)^(r+2))) n :=
  signed_nonneg (euler_mult _) (euler_mult _) (table f g hf) (inverse f g hf) r n


/-- Count each permitted block of residue degree f(p) once. -/
def weight (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p / f p

theorem weight_add (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    weight f a + weight f b ≤ weight f (a*b) := by
  unfold weight
  let S := (a*b).primeFactors
  have h₁ : a.primeFactors ⊆ S := by
    unfold S
    rw [Nat.primeFactors_mul ha hb]
    exact Finset.subset_union_left
  have h₂ : b.primeFactors ⊆ S := by
    unfold S
    rw [Nat.primeFactors_mul ha hb]
    exact Finset.subset_union_right
  calc
    _ ≤ (∑ p ∈ S, a.factorization p / f p) + (∑ p ∈ S, b.factorization p / f p) :=
      add_le_add (Finset.sum_le_sum_of_subset h₁) (Finset.sum_le_sum_of_subset h₂)
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib, Nat.factorization_mul ha hb]
      exact Finset.sum_le_sum fun p _ => Nat.div_add_div_le_add_div

theorem weight_pos (n : ℕ) (hn : n ≠ 1) (hh : H f g hf n ≠ 0) : 1 ≤ weight f n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hh
  | one => exact (hn rfl).elim
  | prime_pow p e hp he =>
    have hd : f p ∣ e := by
      by_contra h
      exact hh (excluded f g hf hp h).1
    rw [weight,Nat.primeFactors_prime_pow he.ne' hp,Finset.sum_singleton,
      hp.factorization_pow,Finsupp.single_eq_same]
    exact Nat.div_pos (Nat.le_of_dvd he hd) (Nat.pos_of_ne_zero (hf p))
  | coprime a b ha hb hab ia _ =>
    have h : (H f g hf).IsMultiplicative := euler_mult _
    rw [h.map_mul_of_coprime hab] at hh
    exact (ia ha.ne' (left_ne_zero_of_mul hh)).trans
      ((Nat.le_add_right _ _).trans (weight_add f a b (by omega) (by omega)))

theorem exterior_support (r n : ℕ) (hne : (U f g hf * (1-H f g hf)^r) n ≠ 0) :
    r ≤ weight f n := by
  have h : (H f g hf).IsMultiplicative := euler_mult _
  exact Nat.le_of_not_lt fun hl => hne (delayed_support (U f g hf) (weight f)
    (weight_add f) h.map_one (weight_pos f g hf) r n hl)

/-- Every prime-power exponent on support is a multiple of the local degree. -/
def Correct (A : AF) : Prop := ∀ n, A n ≠ 0 → ∀ p, f p ∣ n.factorization p

theorem correct_mul {a b : AF} (ha : Correct f a) (hb : Correct f b) :
    Correct f (a*b) := by
  intro n hn p
  by_contra h
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases z : a d.1 = 0
  · rw [z,zero_mul]
  by_cases z' : b d.2 = 0
  · rw [z',mul_zero]
  apply (h _).elim
  rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1,
    Nat.factorization_mul (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
      (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd), add_apply]
  exact dvd_add (ha _ z p) (hb _ z' p)

theorem correct_euler {P : ℕ → PowerSeries ℤ}
    (exc : ∀ p e, p.Prime → ¬f p ∣ e → euler P (p^e) = 0) : Correct f (euler P) := by
  intro n hn q
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one => simp
  | prime_pow p e hp _ =>
    rw [hp.factorization_pow]
    by_cases h : p = q
    · subst q
      rw [Finsupp.single_eq_same]
      exact of_not_not fun hd => hn (exc p e hp hd)
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact dvd_zero _
  | coprime a b _ _ hab ia ib =>
    rw [(euler_mult _).map_mul_of_coprime hab] at hn
    rw [Nat.factorization_mul_of_coprime hab, add_apply]
    exact dvd_add (ia (left_ne_zero_of_mul hn)) (ib (right_ne_zero_of_mul hn))

theorem exterior_degrees (r : ℕ) : Correct f (U f g hf * (1-H f g hf)^r) := by
  apply correct_mul
  · apply correct_euler
    exact fun _ _ hp hd => (excluded f g hf hp hd).2
  have h : Correct f (H f g hf) := by
    apply correct_euler
    exact fun _ _ hp hd => (excluded f g hf hp hd).1
  induction r with
  | zero =>
    rw [pow_zero]
    intro n hn p
    by_cases h1 : n = 1
    · simp [h1]
    exact (hn (ArithmeticFunction.one_apply_ne h1)).elim
  | succ r ih =>
    rw [pow_succ]
    apply correct_mul f ih
    intro n hn p
    by_cases h1 : n = 1
    · simp [h1]
    apply h n _ p
    intro h0
    apply hn
    change (1 : AF) n - H f g hf n = 0
    rw [ArithmeticFunction.one_apply_ne h1,h0,sub_zero]

open GaoParity31 (Kind)

def degree : Kind → ℕ
  | .principal | .ramified => 1
  | .inert => 2
  | .turn => 3

def slots : Kind → ℕ
  | .principal => 6
  | .ramified | .inert => 3
  | .turn => 2

/-- Inverse local polynomial for the product of mass and two signed factors.
The turn identity removes its linear and quadratic terms. -/
def massInv {R : Type*} [CommRing R] (k : Kind) (t : R) : R :=
  match k with
  | .principal | .turn => (1-t)^2
  | .inert => 1-t^2
  | .ramified => 1-t

theorem sextic {R : Type*} [CommRing R] (k : Kind) (t : R) :
    massInv k t * GaoParity31.inv k t ^ 2 = (1 - t ^ degree k) ^ slots k := by
  cases k <;> simp only [massInv,GaoParity31.inv,degree,slots] <;> ring

theorem sextic_exterior (k : ℕ → Kind) (r : ℕ) :
    let f' := fun p => degree (k p)
    let g' := fun p => slots (k p)
    let h' : ∀ p, f' p ≠ 0 := fun p => by dsimp [f']; cases k p <;> decide
    let u := U f' g' h'
    let a := H f' g' h'
    u * a = 1 ∧
    (∀ n, 0 ≤ ((-1 : AF)^(r+2) * (u * (1-a)^(r+2))) n) ∧
    Correct f' (u * (1-a)^r) ∧ (∀ n, (u * (1-a)^r) n ≠ 0 → r ≤ weight f' n) := by
  exact ⟨inverse _ _ _,sign _ _ _ r,exterior_degrees _ _ _ r,exterior_support _ _ _ r⟩


/-- Local power series multiplication is exactly global Dirichlet convolution. -/
theorem euler_mul {P Q : ℕ → PowerSeries ℤ} (hP : ∀ p, coeff 0 (P p) = 1)
    (hQ : ∀ p, coeff 0 (Q p) = 1) :
    euler P * euler Q = euler (fun p => P p * Q p) := by
  have h := (euler_mult P).mul (euler_mult Q)
  have h' := euler_mult (fun p => P p * Q p)
  have h0 : ∀ p, coeff 0 (P p * Q p) = 1 := by
    intro p
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,hP,hQ,mul_one]
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [h.map_one,h'.map_one]
  | coprime a b _ _ hab ia ib =>
    rw [h.map_mul_of_coprime hab, h'.map_mul_of_coprime hab, ia, ib]
  | prime_pow p e hp _ =>
    rw [euler_pow (P := fun p => P p * Q p) h0 hp,
      ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun x y => euler P x * euler Q y), Nat.sum_divisors_prime_pow hp, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hp.pos,
      euler_pow hP hp, euler_pow hQ hp]

def muMass (k : ℕ → Kind) : AF := euler (fun p => massInv (k p) X)
def muSigned (k : ℕ → Kind) : AF := euler (fun p => GaoParity31.inv (k p) X)

theorem degree_ne (k : ℕ → Kind) (p : ℕ) : degree (k p) ≠ 0 := by
  cases k p <;> decide

def sexticH (k : ℕ → Kind) : AF :=
  H (fun p => degree (k p)) (fun p => slots (k p)) (degree_ne k)
def sexticU (k : ℕ → Kind) : AF :=
  U (fun p => degree (k p)) (fun p => slots (k p)) (degree_ne k)

theorem sextic_product (k : ℕ → Kind) :
    muMass k * muSigned k ^ 2 = sexticU k := by
  have hm : ∀ p, coeff 0 (massInv (k p) (X : PowerSeries ℤ)) = 1 := by
    intro p
    cases k p <;> simp [massInv,coeff_zero_eq_constantCoeff_apply]
  have hs : ∀ p, coeff 0 (GaoParity31.inv (k p) (X : PowerSeries ℤ)) = 1 := by
    intro p
    cases k p <;> simp [GaoParity31.inv,coeff_zero_eq_constantCoeff_apply]
  have hss : ∀ p, coeff 0 (GaoParity31.inv (k p) (X : PowerSeries ℤ) *
      GaoParity31.inv (k p) X) = 1 := by
    intro p
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      hs,mul_one]
  unfold muMass muSigned sexticU U
  rw [pow_two,euler_mul (P := fun p => GaoParity31.inv (k p) X)
    (Q := fun p => GaoParity31.inv (k p) X) hs hs]
  rw [euler_mul (P := fun p => massInv (k p) X)
    (Q := fun p => GaoParity31.inv (k p) X * GaoParity31.inv (k p) X) hm hss]
  apply congrArg euler
  funext p
  rw [← pow_two,sextic]
  simp only [localU,map_pow,map_sub,map_one,expand_X]

/-- Only the two inverse identities remain to identify the actual coefficients. -/
theorem sextic_identify (k : ℕ → Kind) (a₀ a₁ : AF)
    (h₀ : muMass k * a₀ = 1) (h₁ : muSigned k * a₁ = 1) :
    sexticH k = a₀ * a₁ ^ 2 := by
  have hc : sexticU k * (a₀ * a₁ ^ 2) = 1 := by
    rw [← sextic_product]
    calc
      _ = (muMass k * a₀) * (muSigned k * a₁)^2 := by ring
      _ = _ := by rw [h₀,h₁,one_pow,mul_one]
  have hi : sexticU k * sexticH k = 1 := inverse _ _ _
  calc
    _ = (sexticU k * (a₀ * a₁^2)) * sexticH k := by rw [hc,one_mul]
    _ = (sexticU k * sexticH k) * (a₀ * a₁^2) := by ring
    _ = _ := by rw [hi,one_mul]

end LocalOrders31

#print axioms LocalOrders31.euler_mult
#print axioms LocalOrders31.euler_pow
#print axioms LocalOrders31.euler_inverse
#print axioms LocalOrders31.coeff_minus
#print axioms LocalOrders31.coeff_positive
#print axioms LocalOrders31.inverse
#print axioms LocalOrders31.prime_power
#print axioms LocalOrders31.excluded
#print axioms LocalOrders31.table
#print axioms LocalOrders31.sign
#print axioms LocalOrders31.weight_add
#print axioms LocalOrders31.weight_pos
#print axioms LocalOrders31.exterior_support
#print axioms LocalOrders31.correct_mul
#print axioms LocalOrders31.correct_euler
#print axioms LocalOrders31.exterior_degrees
#print axioms LocalOrders31.sextic
#print axioms LocalOrders31.sextic_exterior
#print axioms LocalOrders31.euler_mul
#print axioms LocalOrders31.sextic_product
#print axioms LocalOrders31.sextic_identify

