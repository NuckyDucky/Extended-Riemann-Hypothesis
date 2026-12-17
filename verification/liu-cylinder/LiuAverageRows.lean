import LiuAveragePhase
import Mathlib.Algebra.BigOperators.Field

/-!
Finite averages on the cylinder. The odd-prime average of a single
base-p carry in the even factorial rows is exactly (p-1)/(2p).
All estimates below are finite, including for signed real coefficients.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Finset

def density (p : Nat.Primes) : ℝ := ((p.val : ℝ)-1)/(2*p.val)

theorem density_bounds (p : Nat.Primes) : 1/4 ≤ density p ∧ density p ≤ 1/2 := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  unfold density
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

theorem carry_repeat {p : ℕ} (hp : 0 < p) (n : ℕ) :
    carry p (n+p) = carry p n := by
  unfold carry
  rw [show 2*(n+p) = 2*n+p+p by omega, Nat.add_div_right _ hp, Nat.add_div_right _ hp]
  exact congrArg Nat.cast (show (2*n/p+1+1)%2 = (2*n/p)%2 by omega)

theorem carry_count (p : ℕ) (hp : 0 < p) :
    (∑ j ∈ range p, carry p j) = (↑(p/2 : ℕ) : ℝ) := by
  have he := sum_range_add (carry p) (p-p/2) (p/2)
  rw [show p-p/2+p/2=p by omega] at he
  have hz : (∑ j ∈ range (p-p/2), carry p j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    simp [carry, Nat.div_eq_of_lt (show 2*j < p by omega)]
  have hu : (∑ j ∈ range (p/2), carry p (p-p/2+j)) = ∑ _j ∈ range (p/2), (1:ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have e : 2*(p-p/2+j)/p = 1 := by
      rw [show 2*(p-p/2+j) = (2*(p-p/2+j)-p)+p by omega,
        Nat.add_div_right _ hp, Nat.div_eq_of_lt (by omega)]
    simp [carry, e]
  rw [he, hz, hu]
  simp

theorem carry_total (p : Nat.Primes) (ho : p.val ≠ 2) :
    (∑ j ∈ range p.val, carry p.val j) = p.val * density p := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  obtain ⟨r,hr⟩ := p.property.odd_of_ne_two ho
  have hq : 2 * ((p.val/2 : ℕ) : ℝ) + 1 = p.val := by
    exact_mod_cast (show 2*(p.val/2)+1=p.val by omega)
  rw [carry_count _ p.property.pos,density]
  field_simp
  linarith

def bit (p n : ℕ) : ℝ := (((n / p) % 2 : ℕ) : ℝ)
def wave (p n : ℕ) : ℝ := 1 - 2 * bit p n
def box (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range L, f (n+j)) / L
def avg (L : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | k+1 => box L (avg L f k)
theorem wave_flip {p : ℕ} (hp : 0 < p) (n : ℕ) : wave p (n+p) = -wave p n := by
  unfold wave bit
  rw [Nat.add_div_right _ hp]
  have h : ((n/p+1)%2:ℕ) + (n/p)%2 = 1 := by omega
  have g : ((((n/p+1)%2:ℕ):ℝ) + (((n/p)%2:ℕ):ℝ)) = 1 := by exact_mod_cast h
  linarith
theorem end_terms (f : ℕ → ℝ) (L p n : ℕ) (h : ∀ a, f (a+p) = -f a) :
    2 * (∑ j ∈ range L, f (n+j)) =
    (∑ j ∈ range p, f (n+j)) - ∑ j ∈ range p, f (n+L+j) := by
  have he := sum_range_add (fun j => f (n+j)) L p
  rw [Nat.add_comm L p,sum_range_add] at he
  have g (j : ℕ) : f (n+p+j) = -f (n+j) := by
    rw [show n+p+j=n+j+p by omega, h]
  simp only [g, sum_neg_distrib, ← Nat.add_assoc] at he
  linarith
theorem avg_flip (p L : ℕ) (f : ℕ → ℝ) (h : ∀ a, f (a+p) = -f a) (k n : ℕ) :
    avg L f k (n+p) = -avg L f k n := by
  induction k generalizing n with
  | zero => exact h n
  | succ k ih =>
    simp only [avg,box]
    have e (j : ℕ) : avg L f k (n+p+j) = -avg L f k (n+j) := by
      rw [show n+p+j=n+j+p by omega, ih]
    simp only [e, sum_neg_distrib, neg_div]
theorem edge_bound {f : ℕ → ℝ} {a : ℝ} (h : ∀ b, |f b| ≤ a) (n p : ℕ) :
    |∑ j ∈ range p, f (n+j)| ≤ p*a := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h (n+j))).trans
    (by simp))
theorem avg_wave {p : ℕ} (hp : 0 < p) (L k n : ℕ) :
    |avg L (wave p) k n| ≤ ((p:ℝ)/L)^k := by
  induction k generalizing n with
  | zero =>
    rw [avg,pow_zero]
    unfold wave bit
    rcases (show n/p%2=0 ∨ n/p%2=1 by omega) with h|h <;> norm_num [h]
  | succ k ih =>
    have he := end_terms (avg L (wave p) k) L p n (avg_flip p L _ (wave_flip hp) k)
    have ha := (abs_sub _ _).trans (add_le_add (edge_bound ih n p) (edge_bound ih (n+L) p))
    rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
    rw [avg,box,abs_div,abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ (L:ℝ)),pow_succ,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
theorem avg_const {L : ℕ} (hl : 0 < L) (k n : ℕ) (c : ℝ) :
    avg L (fun _ => c) k n = c := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hl' : (0:ℝ) < L := by exact_mod_cast hl
    simp only [avg,box,ih,sum_const,card_range,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hl'.ne'
theorem avg_parity {L : ℕ} (hl : 0 < L) (p k n : ℕ) :
    avg L (wave p) k n = 1 - 2 * avg L (bit p) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hl' : (0:ℝ) < L := by exact_mod_cast hl
    simp only [avg,box,ih,sum_sub_distrib, sum_const,card_range,nsmul_eq_mul,← mul_sum]
    field_simp
def reading (P : Finset Nat.Primes) (x : Nat.Primes → ℝ) (n : ℕ) :=
    ∑ p ∈ P, x p * bit p.val n
theorem avg_read (L k n : ℕ) (P : Finset Nat.Primes) (x : Nat.Primes → ℝ) :
    avg L (reading P x) k n = ∑ p ∈ P, x p * avg L (bit p.val) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [avg,box,ih]
    rw [Finset.sum_comm, Finset.sum_div]
    apply sum_congr rfl
    intro p _
    rw [← Finset.mul_sum,mul_div_assoc]
theorem loss {L : ℕ} (hl : 0 < L) (k n : ℕ) (P : Finset Nat.Primes) (x : Nat.Primes → ℝ) :
    |(∑ p ∈ P, x p) - 2 * avg L (reading P x) k n| ≤
    ∑ p ∈ P, |x p| * ((p.val:ℝ)/L)^k := by
  rw [avg_read, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [show x p - 2 * (x p * avg L (bit p.val) k n) =
      x p * avg L (wave p.val) k n by rw [avg_parity hl]; ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (avg_wave p.property.pos L k n) (abs_nonneg _)

theorem shifted_zero {p : ℕ} {f : ℕ → ℝ} (hper : ∀ n, f (n+p) = f n)
    (hz : (∑ j ∈ range p, f j) = 0) (n : ℕ) :
    (∑ j ∈ range p, f (n+j)) = 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have h := sum_range_succ' (fun j => f (n+j)) p
    rw [sum_range_succ, ih, hper] at h
    have he : (∑ j ∈ range p, f (n+(j+1))) = ∑ j ∈ range p, f (n+1+j) := by
      exact sum_congr rfl fun j _ => congrArg f (by omega)
    rw [Nat.add_zero, he] at h
    linarith

theorem avg_zero {p : ℕ} {f : ℕ → ℝ} (hz : ∀ n, (∑ j ∈ range p, f (n+j)) = 0)
    (L k n : ℕ) : (∑ j ∈ range p, avg L f k (n+j)) = 0 := by
  induction k generalizing n with
  | zero => exact hz n
  | succ k ih =>
    simp only [avg,box,← sum_div]
    rw [sum_comm]
    have he (b : ℕ) : (∑ j ∈ range p, avg L f k (n+j+b)) = 0 := by
      simpa only [add_right_comm n _ b] using ih (n+b)
    simp [he]

theorem partial_sum {p : ℕ} (hp : 0 < p) {f : ℕ → ℝ}
    (hz : ∀ n, (∑ j ∈ range p, f (n+j)) = 0) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ b, |f b| ≤ a) (L n : ℕ) :
    |∑ j ∈ range L, f (n+j)| ≤ p*a := by
  induction L using Nat.strong_induction_on generalizing n with
  | ind L ih =>
    by_cases h : L < p
    · exact (edge_bound hf n L).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h.le) ha)
    have he := sum_range_add (fun j => f (n+j)) p (L-p)
    rw [show p+(L-p)=L by omega, hz, zero_add] at he
    rw [he]
    simpa only [add_assoc] using ih (L-p) (by omega) (n+p)

theorem avg_decay {p : ℕ} (hp : 0 < p) {f : ℕ → ℝ}
    (hz : ∀ n, (∑ j ∈ range p, f (n+j)) = 0) (hf : ∀ b, |f b| ≤ 1)
    (L k n : ℕ) : |avg L f k n| ≤ ((p:ℝ)/L)^k := by
  induction k generalizing n with
  | zero => simpa only [avg,pow_zero] using hf n
  | succ k ih =>
    rw [avg,box,abs_div,abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ (L:ℝ)),
      pow_succ',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (partial_sum hp (avg_zero hz L k)
      (by positivity) ih L n) (Nat.cast_nonneg _)

theorem avg_offset {L : ℕ} (hl : 0 < L) (f : ℕ → ℝ) (k n : ℕ) (c : ℝ) :
    avg L (fun j => f j - c) k n = avg L f k n - c := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hl' : (0:ℝ) < L := by exact_mod_cast hl
    simp only [avg,box,ih,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div]
    rw [mul_div_cancel_left₀ _ hl'.ne']

theorem avg_carry {L : ℕ} (hl : 0 < L) (p : Nat.Primes) (ho : p.val ≠ 2) (k n : ℕ) :
    |avg L (carry p.val) k n - density p| ≤ ((p.val:ℝ)/L)^k := by
  rw [← avg_offset hl]
  apply avg_decay p.property.pos
  · refine shifted_zero (p:=p.val) (f:=fun j => carry p.val j - density p)
      (fun j => by rw [carry_repeat p.property.pos]) ?_
    rw [sum_sub_distrib,carry_total p ho,sum_const,card_range,nsmul_eq_mul,sub_self]
  · intro j
    obtain ⟨h1,h2⟩ := density_bounds p
    unfold carry
    rw [abs_le]
    rcases (show 2*j/p.val%2=0 ∨ 2*j/p.val%2=1 by omega) with h|h <;>
      norm_num [h] <;> constructor <;> linarith

theorem avg_congr {L k n : ℕ} {f g : ℕ → ℝ}
    (he : ∀ j, n ≤ j → j ≤ n + k*L → f j = g j) :
    avg L f k n = avg L g k n := by
  induction k generalizing n with
  | zero => exact he n le_rfl (by simp)
  | succ k ih =>
    simp only [avg,box]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    apply ih
    intro b hb hb'
    rw [Nat.succ_mul] at he
    exact he b (by omega) (by omega)

theorem avg_linear (F : Nat.Primes → ℕ → ℝ)
    (L k n : ℕ) (P : Finset Nat.Primes) (x : Nat.Primes → ℝ) :
    avg L (fun m => ∑ p ∈ P, x p * F p m) k n = ∑ p ∈ P, x p * avg L (F p) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [avg,box,ih]
    rw [Finset.sum_comm, Finset.sum_div]
    apply sum_congr rfl
    intro p _
    rw [← Finset.mul_sum,mul_div_assoc]

def row (H : ℝ) (P : Finset Nat.Primes) (x : Nat.Primes → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, x p * (decode H n).factorization p.val

/-- One family of nonnegative averaging coefficients works for every signed paint. -/
theorem row_error {H : ℝ} (hH : H ≠ 0) {L : ℕ} (hl : 0 < L)
    (k n : ℕ) (P : Finset Nat.Primes) (x : Nat.Primes → ℝ)
    (hw : ∀ p ∈ P, p.val ≠ 2 ∧ 2*(n+k*L) < p.val^2) :
    |avg L (row H P x) k n - ∑ p ∈ P, x p * density p| ≤
      ∑ p ∈ P, |x p| * ((p.val:ℝ)/L)^k := by
  have he : avg L (row H P x) k n =
      avg L (fun m => ∑ p ∈ P, x p * carry p.val m) k n := by
    apply avg_congr
    intro j _ hj
    unfold row
    rw [decode_eq hH]
    apply sum_congr rfl
    intro p hp
    rw [carry_eq p j ((Nat.mul_le_mul_left 2 hj).trans_lt (hw p hp).2)]
  rw [he,avg_linear (fun p => carry p.val), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (avg_carry hl p (hw p hp).1 k n) (abs_nonneg _)

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.carry_total
#print axioms FieldTarget.LiuAverage.loss
#print axioms FieldTarget.LiuAverage.row_error
