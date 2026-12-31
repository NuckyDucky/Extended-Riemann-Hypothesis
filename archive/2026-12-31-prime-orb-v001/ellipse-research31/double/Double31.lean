import Pair31
import Mathlib.Data.Nat.Factorization.Induction

noncomputable section
namespace E31.Double
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows

/-- Total valuation on nonprincipal split primes, including repeated factors. -/
def turns (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => if coeff true p = -1 then k else 0)

theorem turns_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    turns (m*n) = turns m + turns n := by
  unfold turns
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index']
  · intro p; simp
  intro p i j
  split <;> simp

theorem turns_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    turns (p^k) = if coeff true p = -1 then k else 0 := by
  rw [turns, hp.factorization_pow, Finsupp.sum_single_index]
  simp

theorem turns_prime {p : ℕ} (hp : p.Prime) (ht : coeff true p = -1) : turns p = 1 := by
  simpa [ht] using turns_power hp 1

theorem turns_mono {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : turns a ≤ turns b := by
  obtain ⟨k,rfl⟩ := hd
  rw [turns_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  omega

def Channel (t : ℕ) (a m : ℝ) : Prop :=
  (t = 0 ∧ a = m) ∨ (t = 1 ∧ 2*a = -m) ∨ (2 ≤ t ∧ 4*|a| ≤ m)

theorem mass_nonneg (n : ℕ) : 0 ≤ coeff false n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Mass.count hn]
  unfold reps
  positivity

theorem abs_le_mass {n : ℕ} : |coeff true n| ≤ coeff false n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨ha,hb⟩ := Pair.counts hn
  have hA : 0 ≤ (reps A n : ℝ) := by unfold reps; positivity
  have hB : 0 ≤ (reps B n : ℝ) := by unfold reps; positivity
  rw [abs_le]
  constructor <;> linarith

theorem turn_channel (k : ℕ) : Channel k (wheel k) ((k:ℝ)+1) := by
  match k with
  | 0 => left; norm_num [wheel]
  | 1 => right; left; norm_num [wheel]
  | 2 => right; right; norm_num [wheel]
  | k+3 =>
    right; right
    refine ⟨by omega,?_⟩
    unfold wheel
    split_ifs <;> norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem prime_channel {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Channel (turns (p^k)) (coeff true (p^k)) (coeff false (p^k)) := by
  rw [turns_power hp]
  by_cases h23 : p = 23
  · subst p
    have ht : coeff true 23 = 1 := by simpa using at_ramified true 1
    left
    norm_num [ht,at_ramified]
  obtain ⟨g,hg⟩ := regular hp h23
  rw [(at_regular hp hg k).1, (at_regular hp hg k).2, (first_regular hp hg).2]
  rcases joint_values g with ⟨he,hs⟩|⟨he,hs⟩|⟨he,hs⟩
  · left; norm_num [he,hs,traceAt,heightAt]
  · left; norm_num [he,hs,traceAt,heightAt]
  · simpa [he,hs,traceAt,heightAt] using turn_channel k

theorem channel_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : x.Coprime y)
    (h₁ : Channel (turns x) (coeff true x) (coeff false x))
    (h₂ : Channel (turns y) (coeff true y) (coeff false y)) :
    Channel (turns (x*y)) (coeff true (x*y)) (coeff false (x*y)) := by
  rw [turns_mul hx hy, (multiplicative true).map_mul_of_coprime hc,
    (multiplicative false).map_mul_of_coprime hc]
  have mx := mass_nonneg x
  have my := mass_nonneg y
  have bigx (ht : 2 ≤ turns x) (he : 4*|coeff true x| ≤ coeff false x) :
      Channel (turns x + turns y) (coeff true x * coeff true y) (coeff false x * coeff false y) := by
    right; right
    refine ⟨by omega,?_⟩
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul he abs_le_mass (abs_nonneg _) mx
  have bigy (ht : 2 ≤ turns y) (he : 4*|coeff true y| ≤ coeff false y) :
      Channel (turns x + turns y) (coeff true x * coeff true y) (coeff false x * coeff false y) := by
    right; right
    refine ⟨by omega,?_⟩
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul abs_le_mass he (by positivity) mx
  rcases h₁ with ⟨tx,ex⟩|⟨tx,ex⟩|⟨tx,ex⟩
  · rcases h₂ with ⟨ty,ey⟩|⟨ty,ey⟩|⟨ty,ey⟩
    · left; simp [tx,ty,ex,ey]
    · right; left
      refine ⟨by omega,?_⟩
      rw [ex, mul_left_comm, ey, mul_neg]
    exact bigy ty ey
  · rcases h₂ with ⟨ty,ey⟩|⟨ty,ey⟩|⟨ty,ey⟩
    · right; left
      refine ⟨by omega,?_⟩
      rw [ey, ← mul_assoc, ex, neg_mul]
    · right; right
      refine ⟨by omega,?_⟩
      have e : 4 * (coeff true x * coeff true y) = coeff false x * coeff false y := by
        calc
          _ = (2*coeff true x)*(2*coeff true y) := by ring
          _ = _ := by rw [ex,ey,neg_mul_neg]
      rw [← abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num), ← abs_mul, e, abs_of_nonneg (mul_nonneg mx my)]
    exact bigy ty ey
  exact bigx tx ex

theorem classify (n : ℕ) : Channel (turns n) (coeff true n) (coeff false n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => left; simp [turns]
  | prime_pow p k hp => exact prime_channel hp k
  | coprime a b ha hb hc ia ib => exact channel_mul (by omega) (by omega) hc ia ib

theorem quarter {n : ℕ} (h : 2 ≤ turns n) : 4*|coeff true n| ≤ coeff false n := by
  rcases classify n with ⟨ht,_⟩|⟨ht,_⟩|⟨_,he⟩
  · omega
  · omega
  exact he

theorem both_iff {n : ℕ} (hn : n ≠ 0) :
    (0 < reps A n ∧ 0 < reps B n) ↔ (0 < coeff false n ∧ 2 ≤ turns n) := by
  obtain ⟨ha,hb⟩ := Pair.counts hn
  constructor
  · rintro ⟨hA,hB⟩
    have hA' : 0 < (reps A n : ℝ) := by exact_mod_cast hA
    have hB' : 0 < (reps B n : ℝ) := by exact_mod_cast hB
    refine ⟨by linarith,?_⟩
    rcases classify n with ⟨_,he⟩|⟨_,he⟩|⟨ht,_⟩
    · linarith
    · linarith
    exact ht
  rintro ⟨hm,ht⟩
  have he := quarter ht
  have hi := le_abs_self (coeff true n)
  have lo := neg_le_abs (coeff true n)
  constructor
  · exact_mod_cast (show 0 < (reps A n : ℝ) by linarith)
  · exact_mod_cast (show 0 < (reps B n : ℝ) by linarith)

theorem simultaneous {n : ℕ} (hn : n ≠ 0) (ht : 2 ≤ turns n) :
    0 < reps A n ↔ 0 < reps B n := by
  by_cases h : coeff false n = 0
  · obtain ⟨_,ha,hb⟩ := Pair.mass_zero hn h
    simp [ha,hb]
  have he := (both_iff hn).mpr ⟨lt_of_le_of_ne (mass_nonneg n) (Ne.symm h),ht⟩
  exact iff_of_true he.1 he.2

theorem two_turn_divisors {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : coeff true p = -1) (hu : coeff true q = -1) (hn : n ≠ 0) (hd : p*q ∣ n) :
    2 ≤ turns n := by
  refine le_trans ?_ (turns_mono hn hd)
  rw [turns_mul hp.ne_zero hq.ne_zero,turns_prime hp ht,turns_prime hq hu]

theorem two_fixed {n : ℕ} (hn : n ≠ 0) (hd : 47*178481 ∣ n) :
    4*|coeff true n| ≤ coeff false n ∧ (0 < reps A n ↔ 0 < reps B n) := by
  have hp : Nat.Prime 47 := by norm_num
  have ht := two_turn_divisors hp Pair.prime_178481
    (Pair.turn hp (by decide) (x := -4) (y := 3) (by decide)).1
    (Pair.turn Pair.prime_178481 (by decide) (x := 166) (y := 177) (by decide)).1 hn hd
  exact ⟨quarter ht,simultaneous hn ht⟩

theorem mersenne {n : ℕ} (hn : 0 < n) (hd : 23 ∣ n) :
    4*|coeff true (2^n-1)| ≤ coeff false (2^n-1) ∧
    (0 < reps A ↑(2^n-1 : ℕ) ↔ 0 < reps B ↑(2^n-1 : ℕ)) := by
  have h : (1:ℕ) < 2^n := one_lt_pow₀ (by decide) hn.ne'
  apply two_fixed (by omega)
  rw [show 47*178481 = (2^23-1 : ℕ) by decide]
  exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (2:ℕ))).mpr hd

theorem only_A {n : ℕ} (hn : n ≠ 0) :
    (0 < reps A n ∧ reps B n = 0) ↔ (0 < coeff false n ∧ turns n = 0) := by
  obtain ⟨ha,hb⟩ := Pair.counts hn
  constructor
  · rintro ⟨hA,hB⟩
    have hA' : 0 < (reps A n : ℝ) := by exact_mod_cast hA
    have hB' : (reps B n : ℝ) = 0 := by exact_mod_cast hB
    have hm : 0 < coeff false n := by linarith
    refine ⟨hm,?_⟩
    rcases classify n with ⟨ht,_⟩|⟨_,he⟩|⟨ht,_⟩
    · exact ht
    · linarith
    have := ((both_iff hn).mpr ⟨hm,ht⟩).2
    omega
  rintro ⟨hm,ht⟩
  have he : coeff true n = coeff false n := by
    rcases classify n with ⟨_,he⟩|⟨tx,_⟩|⟨tx,_⟩
    · exact he
    · omega
    · omega
  constructor
  · exact_mod_cast (show 0 < (reps A n : ℝ) by linarith)
  · exact_mod_cast (show (reps B n : ℝ) = 0 by linarith)

theorem only_B {n : ℕ} (hn : n ≠ 0) :
    (0 < reps B n ∧ reps A n = 0) ↔ (0 < coeff false n ∧ turns n = 1) := by
  obtain ⟨ha,hb⟩ := Pair.counts hn
  constructor
  · rintro ⟨hB,hA⟩
    have hA' : (reps A n : ℝ) = 0 := by exact_mod_cast hA
    have hB' : 0 < (reps B n : ℝ) := by exact_mod_cast hB
    have hm : 0 < coeff false n := by linarith
    refine ⟨hm,?_⟩
    rcases classify n with ⟨_,he⟩|⟨ht,_⟩|⟨ht,_⟩
    · linarith
    · exact ht
    have := ((both_iff hn).mpr ⟨hm,ht⟩).1
    omega
  rintro ⟨hm,ht⟩
  have he : 2 * coeff true n = -coeff false n := by
    rcases classify n with ⟨tx,_⟩|⟨_,he⟩|⟨tx,_⟩
    · omega
    · exact he
    · omega
  constructor
  · exact_mod_cast (show 0 < (reps B n : ℝ) by linarith)
  · exact_mod_cast (show (reps A n : ℝ) = 0 by linarith)

#print axioms only_A
#print axioms only_B
#print axioms turns_prime
#print axioms mass_nonneg
#print axioms abs_le_mass
#print axioms turn_channel
#print axioms turns_mul
#print axioms turns_power
#print axioms turns_mono
#print axioms prime_channel
#print axioms channel_mul
#print axioms classify
#print axioms quarter
#print axioms both_iff
#print axioms simultaneous
#print axioms two_turn_divisors
#print axioms two_fixed
#print axioms mersenne
end E31.Double


