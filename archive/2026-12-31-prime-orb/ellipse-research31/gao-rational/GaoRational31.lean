import LocalOrders31

/-! Global coefficient identities for squarefree ideal numerators and rational
singleton parity. Every label is explicit. The analytic transfer is separate. -/
noncomputable section
namespace GaoRational31
open DelaySign31 LocalOrders31 GaoParity31 PowerSeries

variable (k : ℕ → Kind) (z : ℕ)

def Q : AF := euler (fun p => sq (k p) X)
def G : AF := euler (fun p => flip (p ≤ z) (k p) X)
def Num : AF := euler (fun p => num (p ≤ z) (k p) X)
def Den : AF := euler (fun p => den (p ≤ z) (k p) X)
def Double : AF := euler (fun p => expand 2 (by decide) (GaoParity31.inv (k p) X))
def count (n : ℕ) := (n.primeFactors.filter fun p => z < p ∧ n.factorization p = 1).card

theorem Q_zero (p : ℕ) : coeff 0 (sq (k p) (X : PowerSeries ℤ)) = 1 := by
  cases k p <;> simp [GaoParity31.sq,coeff_zero_eq_constantCoeff_apply]

theorem B_zero (p : ℕ) : coeff 0 (GaoParity31.inv (k p) (X : PowerSeries ℤ)) = 1 := by
  cases k p <;> simp [GaoParity31.inv,coeff_zero_eq_constantCoeff_apply]

theorem square_identity : Q k * muSigned k = Double k := by
  unfold Q muSigned Double
  rw [euler_mul (P := fun p => sq (k p) X)
    (Q := fun p => GaoParity31.inv (k p) X) (Q_zero k) (B_zero k)]
  apply congrArg euler
  funext p
  rw [square_local]
  cases k p <;> simp [GaoParity31.inv,expand_X]

theorem double_square (d : ℕ) : Double k (d^2) = muSigned k d := by
  by_cases h : d = 0
  · simp [h]
  change (if d^2 = 0 then _ else _) = (if d = 0 then _ else _)
  rw [ite_eq_right (pow_ne_zero 2 h),ite_eq_right h]
  simp only [Finsupp.prod,Nat.factorization_pow]
  rw [show (2 • d.factorization).support = d.factorization.support by
        ext p
        simp]
  apply Finset.prod_congr rfl
  intro p _
  simp

theorem double_support (n : ℕ) (h : Double k n ≠ 0) : ∃ d : ℕ, n = d^2 := by
  have h0 (p : ℕ) : coeff 0 (expand 2 (by decide) (GaoParity31.inv (k p)
      (X : PowerSeries ℤ))) = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using B_zero k p
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0,by decide⟩
  | one => exact ⟨1,by decide⟩
  | prime_pow p e hp _ =>
    by_cases hd : 2 ∣ e
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨p^d,by rw [Nat.mul_comm, pow_mul]⟩
    · apply (h _).elim
      unfold Double
      rw [euler_pow (P := fun q => expand 2 (by decide) (GaoParity31.inv (k q) X)) h0 hp]
      exact coeff_expand_of_not_dvd _ _ _ hd
  | coprime a b _ _ hab ia ib =>
    have hm : (Double k).IsMultiplicative := euler_mult _
    rw [hm.map_mul_of_coprime hab] at h
    obtain ⟨x,rfl⟩ := ia (left_ne_zero_of_mul h)
    obtain ⟨y,rfl⟩ := ib (right_ne_zero_of_mul h)
    exact ⟨x*y,(mul_pow x y 2).symm⟩

theorem abs_local (a : Kind) (e : ℕ) :
    |coeff e (sq a (X : PowerSeries ℤ))| =
    |coeff e (GaoParity31.inv a (X : PowerSeries ℤ))| := by
  cases a <;> rcases e with _ | (_ | (_ | e)) <;>
    simp [GaoParity31.sq,GaoParity31.inv,sub_sq,add_sq,two_mul,coeff_one,coeff_X,coeff_X_pow]

theorem abs_Q (n : ℕ) : |Q k n| = |muSigned k n| := by
  have hq : (Q k).IsMultiplicative := euler_mult _
  have hb : (muSigned k).IsMultiplicative := euler_mult _
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [hq.map_one,hb.map_one]
  | prime_pow p e hp _ =>
    unfold Q muSigned
    rw [euler_pow (P := fun q => sq (k q) X) (Q_zero k) hp,
      euler_pow (P := fun q => GaoParity31.inv (k q) X) (B_zero k) hp]
    exact abs_local _ _
  | coprime a b _ _ hab ia ib =>
    rw [hq.map_mul_of_coprime hab,hb.map_mul_of_coprime hab,abs_mul,abs_mul,ia,ib]

theorem flip_coeff (p e : ℕ) :
    coeff e (flip (p ≤ z) (k p) (X : PowerSeries ℤ)) =
    (-1 : ℤ)^(if z < p ∧ e = 1 then 1 else 0 : ℕ) *
      coeff e (GaoParity31.inv (k p) X) := by
  by_cases hp : p ≤ z
  · simp [GaoParity31.flip,hp,Nat.not_lt.mpr hp]
  cases k p <;> rcases e with _ | (_ | (_ | e)) <;>
    simp [GaoParity31.flip,hp,Nat.lt_of_not_ge hp,GaoParity31.inv,sub_sq,add_sq,two_mul,
      coeff_one,coeff_X,coeff_X_pow]

theorem flip_identity (n : ℕ) :
    G k z n = (-1 : ℤ)^(count z n) * muSigned k n := by
  by_cases h : n = 0
  · simp [h]
  have hc : count z n =
      ∑ p ∈ n.primeFactors, (if z < p ∧ n.factorization p = 1 then 1 else 0 : ℕ) := by
    simp [count]
  change (if n = 0 then _ else _) = _ * (if n = 0 then _ else _)
  rw [ite_eq_right h,ite_eq_right h]
  simp only [Finsupp.prod,Nat.support_factorization]
  rw [hc,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => flip_coeff k z p _

theorem correction (ram : ∀ p, k p = .ramified → p ≤ z) :
    G k z * Den k z = Q k * Num k z := by
  have fg (p : ℕ) : coeff 0 (flip (p ≤ z) (k p) (X : PowerSeries ℤ)) = 1 := by
    rw [flip_coeff,B_zero]
    simp
  have fd (p : ℕ) : coeff 0 (den (p ≤ z) (k p) (X : PowerSeries ℤ)) = 1 := by
    by_cases h : p ≤ z
    · simpa [den,h] using Q_zero k p
    · cases k p <;> simp [den,h,eps,coeff_zero_eq_constantCoeff_apply]
  have fnm (p : ℕ) : coeff 0 (num (p ≤ z) (k p) (X : PowerSeries ℤ)) = 1 := by
    by_cases h : p ≤ z
    · simpa [num,h] using B_zero k p
    · simp [num,h,coeff_zero_eq_constantCoeff_apply]
  unfold G Den Q Num
  rw [euler_mul (P := fun p => flip (p ≤ z) (k p) X)
       (Q := fun p => den (p ≤ z) (k p) X) fg fd,
      euler_mul (P := fun p => sq (k p) X)
       (Q := fun p => num (p ≤ z) (k p) X) (Q_zero k) fnm]
  apply congrArg euler
  funext p
  exact flip_local _ _ _ (ram p)


theorem rational_row (n : ℕ) :
    (if Even (count z n) ∧ 0 < count z n then 2 * muSigned k n else 0) =
      muSigned k n + G k z n - (if count z n = 0 then 2 * muSigned k n else 0) := by
  rw [flip_identity,neg_one_pow_eq_ite]
  by_cases h : count z n = 0
  · simp [h]
    ring
  · by_cases he : Even (count z n) <;> simp [he,h,Nat.pos_of_ne_zero h,two_mul]

theorem square_sample {p : ℕ} (hp : p.Prime) :
    (k p = .turn → Q k (p^2) = 1 ∧ muSigned k (p^2) = 1) ∧
    (k p = .inert → Q k (p^2) = 1 ∧ muSigned k (p^2) = -1) := by
  unfold Q muSigned
  rw [euler_pow (P := fun q => GaoParity31.sq (k q) X) (Q_zero k) hp,
      euler_pow (P := fun q => GaoParity31.inv (k q) X) (B_zero k) hp]
  constructor <;> intro h <;> simp [h,GaoParity31.sq,GaoParity31.inv,coeff_one,coeff_X,coeff_X_pow]

theorem count_square {p : ℕ} (hp : p.Prime) : count z (p^2) = 0 := by
  simp [count,Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp,hp.factorization_pow]

end GaoRational31

#print axioms GaoRational31.square_identity
#print axioms GaoRational31.double_square
#print axioms GaoRational31.double_support
#print axioms GaoRational31.abs_local
#print axioms GaoRational31.abs_Q
#print axioms GaoRational31.flip_coeff
#print axioms GaoRational31.flip_identity
#print axioms GaoRational31.correction
#print axioms GaoRational31.rational_row
#print axioms GaoRational31.square_sample
#print axioms GaoRational31.count_square

