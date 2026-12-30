import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace OrbTowers30.FoldSeries
open PowerSeries Finset
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]

noncomputable def egf (τ : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n => τ n * algebraMap ℚ A (1/(n.factorial:ℚ))

noncomputable def scaled (a : A) (τ : ℕ → A) := C (-a) * rescale (2:A) (egf τ)
noncomputable def y (a : A) : A⟦X⟧ := C (-4*a) * X^2

lemma exp_zero (U : A⟦X⟧) (hu : constantCoeff U=0) :
    constantCoeff ((exp A).subst U) = 1 := by
  have h : constantCoeff ((exp A).subst U) = algebraMap A A (constantCoeff (exp A)) :=
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (a:=U) hu (exp A)
  rw [h,constantCoeff_exp,map_one]

lemma only_constant (F : A⟦X⟧) (hc : constantCoeff F=1) (hd : derivative F=0) :
    F=1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have h := coeff_derivative F n
    rw [hd,map_zero] at h
    rw [coeff_one,ite_eq_right (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp h.symm).resolve_right
      (show (n:A)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)

/-- A formal first-order uniqueness argument avoids composition of logarithms. -/
lemma exp_factor (P R B : A⟦X⟧) (hp : constantCoeff P=0) (hr : constantCoeff R=0)
    (hb : constantCoeff B=1) (hd : B * derivative (P-R) = derivative B) :
    (exp A).subst P = B * (exp A).subst R := by
  have hs := HasSubst.of_constantCoeff_zero' hp
  have ht := HasSubst.of_constantCoeff_zero' hr
  have hn : constantCoeff (-P)=0 := by simp [hp]
  have hu := HasSubst.of_constantCoeff_zero' hn
  have hinv : (exp A).subst P * (exp A).subst (-P) = 1 := by
    apply only_constant
    · rw [map_mul,exp_zero P hp,exp_zero _ hn,mul_one]
    · rw [Derivation.leibniz,derivative_subst hs,derivative_subst hu,derivative_exp,map_neg,
        smul_eq_mul,smul_eq_mul]
      ring
  have he : (B * (exp A).subst R) * (exp A).subst (-P) = 1 := by
    apply only_constant
    · rw [map_mul,map_mul,hb,exp_zero R hr,exp_zero _ hn,one_mul,mul_one]
    · rw [Derivation.leibniz,Derivation.leibniz,derivative_subst ht,derivative_subst hu,
        derivative_exp,map_neg,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← hd,map_sub]
      ring
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hinv) (hinv.trans he.symm)

lemma egf_clear (τ : ℕ → A) (n : ℕ) :
    (n.factorial:A) * coeff n (egf τ) = τ n := by
  have hf := congrArg (algebraMap ℚ A) (show (n.factorial:ℚ) * (1/(n.factorial:ℚ))=1 by
    rw [mul_one_div_cancel (by exact_mod_cast (Nat.factorial_pos n).ne')])
  rw [map_mul,map_natCast,map_one] at hf
  unfold egf
  rw [coeff_mk,mul_left_comm,hf,mul_one]

lemma scaled_clear (a : A) (τ : ℕ → A) (n : ℕ) :
    (n.factorial:A)*coeff n (scaled a τ) = -a * 2^n * τ n := by
  unfold scaled
  rw [coeff_C_mul,coeff_rescale,mul_left_comm,mul_left_comm (n.factorial:A),egf_clear,mul_assoc]

def Diff (a : A) (τ : ℕ → A) (K : A⟦X⟧) :=
  coeff 0 K = 0 ∧
  (∀ m : ℕ, 1 ≤ m → ((2*m+1).factorial:A) * coeff (2*m-1) K = 2^(2*m-1) * τ (2*m+1)) ∧
  (∀ m : ℕ, 1 ≤ m → (m:A) * ((2*m).factorial:A) * coeff (2*m-2) K =
     (m:A) * (2^(2*m-2) * τ (2*m)) - ((2*m).factorial:A) * (2^(2*m-2) * a^(m-1)))

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma ycoeff (a : A) (F : A⟦X⟧) (n : ℕ) :
    coeff n (y a * F) = if 2 ≤ n then -4*a * coeff (n-2) F else 0 := by
  unfold y
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

lemma even_log (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K)
    (m : ℕ) (hm : 1 ≤ m) :
    (m:A) * coeff (2*m) (scaled a τ - y a * K) = -(4*a)^m := by
  have hx := scaled_clear a τ (2*m)
  have hy := hk.2.2 m hm
  have hp : (2:A)^(2*m) = 4*2^(2*m-2) := by
    rw [show (4:A)=2^2 by ring,← pow_add,show 2+(2*m-2)=2*m by omega]
  rw [hp] at hx
  apply mul_left_cancel₀ (show ((2*m).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [map_sub,ycoeff,ite_eq_left (by omega : 2 ≤ 2*m),mul_pow,
      show (4:A)^m = 4*2^(2*m-2) by rw [← hp,pow_mul]; ring,
      show a^m = a * a^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm]]
  linear_combination (m:A)*hx + 4*a*hy

lemma odd_log (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K) (h1 : τ 1 = 0)
    (m : ℕ) : coeff (2*m+1) (scaled a τ - y a * K) = 0 := by
  have hx := scaled_clear a τ (2*m+1)
  apply mul_left_cancel₀ (show ((2*m+1).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [map_sub,ycoeff,mul_zero]
  by_cases hm : 1 ≤ m
  · have hy := hk.2.1 m hm
    rw [ite_eq_left (by omega : 2 ≤ 2*m+1),show 2*m+1-2 = 2*m-1 by omega]
    rw [show (2:A)^(2*m+1)=4*2^(2*m-1) by
      rw [show (4:A)=2^2 by ring,← pow_add,show 2+(2*m-1)=2*m+1 by omega]] at hx
    linear_combination hx + 4*a*hy
  · obtain rfl : m = 0 := by omega
    simpa [h1] using hx

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma euler_coeff (G : A⟦X⟧) (n : ℕ) :
    coeff n (X * derivative G) = (n:A)*coeff n G := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma log_ode (a : A) (τ : ℕ → A) (K : A⟦X⟧) (hk : Diff a τ K) (h1 : τ 1 = 0) :
    (1+y a) * derivative (scaled a τ - y a * K) = derivative (1+y a) := by
  let U := scaled a τ - y a*K
  have he (m : ℕ) (hm : 1 ≤ m) :
      coeff (2*m) (X * derivative U) = -2 * (4*a)^m := by
    rw [euler_coeff,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,even_log a τ K hk m hm]
    ring
  have ho (m : ℕ) : coeff (2*m+1) (X * derivative U) = 0 := by
    rw [euler_coeff,odd_log a τ K hk h1 m,mul_zero]
  apply mul_left_cancel₀ (show (X:A⟦X⟧) ≠ 0 from X_ne_zero)
  change X * ((1+y a) * derivative U) = _
  rw [mul_left_comm,add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add,ycoeff,euler_coeff (1+y a),map_add,coeff_one,y,coeff_C_mul_X_pow]
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    by_cases hm : m=0
    · subst m; norm_num [euler_coeff]
    by_cases h2 : m=1
    · subst m
      rw [he 1 (by decide)]
      norm_num [euler_coeff]
    rw [he m (by omega),ite_eq_left (by omega : 2 ≤ 2*m),
      show 2*m-2=2*(m-1) by omega, he (m-1) (by omega),
      ite_eq_right (by omega : 2*m ≠ 0),ite_eq_right (by omega : 2*m ≠ 2),
      show (4*a)^m = (4*a)*(4*a)^(m-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]]
    ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
    rw [ho,ite_eq_right (by omega : 2*m+1 ≠ 0),ite_eq_right (by omega : 2*m+1 ≠ 2)]
    split
    · rw [show 2*m+1-2=2*(m-1)+1 by omega,ho]
      ring
    · ring

#print axioms log_ode

omit [IsDomain A] [CharZero A] [Algebra ℚ A] in
lemma ypow (a : A) (K : A⟦X⟧) (k n : ℕ) :
    coeff n ((y a * K)^k) =
      if 2*k ≤ n then (-4*a)^k * coeff (n-2*k) (K^k) else 0 := by
  unfold y
  rw [mul_pow,mul_pow,← pow_mul,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp

def Terms (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) :=
  ∀ n j, 2*j ≤ n → ((j+1).factorial:A) * b n j =
      (-4*a)^j * coeff (n-2*j) (K^(j+1))

noncomputable def E (b : ℕ → ℕ → A) (n : ℕ) := ∑ j ∈ range (n/2+1), b n j

lemma exp_partial (a : A) (K : A⟦X⟧) (n : ℕ) :
    coeff n ((exp A).subst (y a * K)) =
      ∑ j ∈ range (n/2+1), coeff j (exp A) * coeff n ((y a*K)^j) := by
  have hz : constantCoeff (y a*K) = 0 := by simp [y]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ range (n/2+1)
  apply mem_range.mpr
  by_contra hn
  apply hj
  change coeff j (exp A) * coeff n ((y a*K)^j) = 0
  rw [ypow,ite_eq_right (by omega : ¬ 2*j ≤ n),mul_zero]

lemma exp_next (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) (hb : Terms a K b)
    (n j : ℕ) (hj : j < n/2) :
    coeff (j+1) (exp A) * coeff n ((y a*K)^(j+1)) = -4*a*b (n-2) j := by
  have hf := congrArg (algebraMap ℚ A) (show (((j+1).factorial):ℚ) *
    (1/((j+1).factorial:ℚ))=1 by rw [mul_one_div_cancel (by exact_mod_cast (Nat.factorial_pos _).ne')])
  rw [map_mul,map_natCast,map_one] at hf
  apply mul_left_cancel₀ (show ((j+1).factorial:A) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [coeff_exp,← mul_assoc,hf,one_mul,ypow,ite_eq_left (by omega : 2*(j+1) ≤ n),
      show n-2*(j+1)=n-2-2*j by omega,mul_left_comm ((j+1).factorial:A),
      hb (n-2) j (by omega),pow_succ' (-4*a),mul_assoc]

lemma exp_exact (a : A) (K : A⟦X⟧) (b : ℕ → ℕ → A) (hb : Terms a K b) :
    (exp A).subst (y a*K) = 1 + y a * PowerSeries.mk (E b) := by
  apply PowerSeries.ext
  intro n
  rw [exp_partial,sum_range_succ',map_add,ycoeff,coeff_zero_eq_constantCoeff_apply,
      constantCoeff_exp,pow_zero,one_mul,add_comm]
  congr 1
  split
  · rw [coeff_mk,E,show (n-2)/2+1=n/2 by omega,mul_sum]
    apply sum_congr rfl
    intro j hj
    exact exp_next a K b hb n j (mem_range.mp hj)
  · rw [show n/2=0 by omega,sum_range_zero]

theorem fold_exp (a : A) (τ : ℕ → A) (K : A⟦X⟧) (b : ℕ → ℕ → A)
    (V : A⟦X⟧) (h0 : τ 0=0) (h1 : τ 1=0) (hk : Diff a τ K)
    (hb : Terms a K b)
    (hv : ∀ n, coeff n V = E b n - if 2 ≤ n then 4*a*E b (n-2) else 0) :
    1 - (exp A).subst (scaled a τ) = C (4*a) * X^2 * (1+V) := by
  have hp : constantCoeff (scaled a τ)=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [h0] using scaled_clear a τ 0
  have hr : constantCoeff (y a*K)=0 := by simp [y]
  have hy : constantCoeff (1+y a)=1 := by simp [y]
  have he : V = (1+y a)*PowerSeries.mk (E b) := by
    apply PowerSeries.ext
    intro n
    rw [hv,add_mul,one_mul,map_add,coeff_mk,ycoeff,coeff_mk]
    split <;> ring
  rw [exp_factor _ _ _ hp hr hy (log_ode a τ K hk h1),exp_exact a K b hb,he]
  unfold y
  rw [neg_mul,map_neg]
  ring

#print axioms fold_exp
end OrbTowers30.FoldSeries

