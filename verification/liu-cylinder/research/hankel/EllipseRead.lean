import EllipsePrimeLaw

/-!
The angular readings alone miss the difference between an empty shell and
an equally occupied shell. The rise over one full turn resolves it. The
decoder sees only the level, with no exponent, primality test or base prime
among its arguments. Its interpretation as a power is proved on prime powers.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def decode (d m : ℤ) : G := if 0 < d then e else if m = 0 then (true,0) else (false,1)
def byCounts (n : ℤ) := decode (diff n) (mass n)
def byCylinder (n : ℤ) := decode (diff n) (reps A (8*n) - reps A n)

theorem rise_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ rise 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      rw [Nat.cast_mul,Nat.cast_ofNat,mass_step (by decide) two_balance]
      exact ih m (by omega) (by omega)
    · have h' : ¬ (2:ℤ) ∣ (n:ℤ) := by exact_mod_cast h
      rw [mass_away (by decide) two_balance h']
      unfold mass reps
      positivity

theorem rise_zero_iff (n : ℕ) (hn : 0 < n) : rise 2 n = 0 ↔ mass n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm := ih m (by omega) (by omega)
      rw [Nat.cast_mul,Nat.cast_ofNat,mass_step (by decide) two_balance]
      have h₂ : 0 ≤ mass m := by unfold mass reps; positivity
      have h₃ := rise_nonneg m (by omega)
      unfold rise at hm h₃ ⊢
      omega
    · have h' : ¬ (2:ℤ) ∣ (n:ℤ) := by exact_mod_cast h
      rw [mass_away (by decide) two_balance h']

theorem every_level {n : ℕ} (hn : 0 < n) : byCylinder n = byCounts n := by
  simp only [byCylinder,byCounts,(slope_two _).1,add_sub_cancel_left,decode,rise_zero_iff n hn]

theorem decode_ray (g : G) (k : ℕ) :
    decode (2 * traceAt g k) (2 * heightAt g k) = baseAt g k := by
  rcases joint_values g with ⟨he,hp⟩|⟨he,hp⟩|⟨he,hp⟩
  · simp [decode,traceAt,baseAt,he]
  · by_cases h : 2 ∣ k <;>
      norm_num [decode,traceAt,heightAt,baseAt,he,hp,alternate,mirrorAt,h]
  · by_cases h : 3 ∣ k
    · have hz : k%3 = 0 := by omega
      norm_num [decode,traceAt,heightAt,baseAt,he,hp,turnAt,wheel,h,hz]
    · have hz : k%3 ≠ 0 := by omega
      have hm : 2*((k:ℤ)+1) ≠ 0 := by omega
      by_cases hu : k%3 = 1 <;>
        simp [decode,traceAt,heightAt,baseAt,he,hp,turnAt,wheel,h,hz,hu,hm]

theorem read_ray {p : ℤ} (hp : Prime p) {g : G} (h : Rule p g) (k : ℕ) :
    byCounts (p^k) = baseAt g k := by
  rw [byCounts,(rays_one hp h k).1,(rays_one hp h k).2,decode_ray]

theorem first_rule {p : ℤ} (hp : Prime p) (hpos : 0 < p) (h23 : ¬p ∣ 23) :
    Rule p (byCounts p) := by
  obtain ⟨g,hg⟩ := exists_rule hp hpos h23
  have hr := read_ray hp hg 1
  rw [pow_one] at hr
  have ht := six_cases ⟨1,by decide⟩ g
  change parity (power g 1) = parity (baseAt g 1) ∧ paint (power g 1) = paint (baseAt g 1) at ht
  have h1 : ∀ a : G, power a 1 = a := by
    simp only [G,Prod.forall]
    decide
  rw [h1] at ht
  rw [hr]
  intro n
  simpa only [←ht.1,←ht.2] using hg n

theorem prime_not23 {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) : ¬(p:ℤ) ∣ 23 := by
  have hh : ¬p ∣ 23 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  exact_mod_cast hh

theorem full_histogram {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (c : G) :
    hits (byCylinder ((p:ℤ)^k)) c = hits (power (byCylinder p) k) c := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hr := first_rule hi (by exact_mod_cast hp.pos) (prime_not23 hp h)
  have hb := every_level (pow_pos hp.pos k)
  rw [Nat.cast_pow] at hb
  rw [hb,every_level hp.pos,read_ray hi hr,all_hits]

theorem identity_sign {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) :
    power (byCylinder p) k = e ↔ reps B ((p:ℤ)^k) < reps A ((p:ℤ)^k) := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hr := first_rule hi (by exact_mod_cast hp.pos) (prime_not23 hp h)
  rw [every_level hp.pos]
  exact (shell_sign (shell_euler hi hr) k).symm

theorem prime_decomposition {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) :
    (byCylinder p = e ∧ reps A p = 4 ∧ reps B p = 0) ∨
    (byCylinder p = (true,0) ∧ reps A p = 0 ∧ reps B p = 0) ∨
    (byCylinder p = (false,1) ∧ reps A p = 0 ∧ reps B p = 2) := by
  have hi := Nat.prime_iff_prime_int.mp hp
  obtain ⟨g,hg⟩ := exists_rule hi (by exact_mod_cast hp.pos) (prime_not23 hp h)
  obtain ⟨hd,hm⟩ := rays_one hi hg 1
  rw [pow_one,(trace_init g).2,diff] at hd
  rw [pow_one,(height_init g).2,mass] at hm
  rw [every_level hp.pos,byCounts,decode,diff,mass]
  rcases joint_values g with ⟨he,hpar⟩|⟨he,hpar⟩|⟨he,hpar⟩
  · left
    rw [ite_eq_left (by omega)]
    exact ⟨rfl,by omega,by omega⟩
  · right; left
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact ⟨rfl,by omega,by omega⟩
  · right; right
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨rfl,by omega,by omega⟩

theorem exceptional_power (k : ℕ) :
    reps A (23^k) = 2 ∧ reps B (23^k) = 0 := by
  induction k with
  | zero => simpa only [pow_zero] using shell_one
  | succ k ih =>
    rw [pow_succ',(counts23 _).1,(counts23 _).2]
    exact ih

#print axioms every_level
#print axioms decode_ray
#print axioms first_rule
#print axioms full_histogram
#print axioms identity_sign
#print axioms prime_decomposition
#print axioms exceptional_power
end FieldTarget.CylinderThesis.Ellipse
