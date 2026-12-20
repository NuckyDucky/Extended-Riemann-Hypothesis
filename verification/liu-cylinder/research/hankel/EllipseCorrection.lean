import EllipseLens

/-!
The correction from two exponents back is linear and exact. Its multiplier
is computed on the prime shell. The identity channel needs only the first
ellipse after this multiplier has been found. Index k denotes exponent k+1.
At 23 the same formula gives the average over the two inertia elements.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def signAt (p : ℤ) : ℤ := mass p / 2 - 1

def corrected (Q : Grid → ℤ) (p : ℤ) : ℕ → ℤ
  | 0 => reps Q p
  | k+1 => reps Q (p^(k+2)) - signAt p * reps Q (p^k)

def twiceHistogram (a b : ℤ) (c : G) : ℤ :=
  2 + (a+2*b-2)*parity c - (a-b)*paint c

theorem sign_at {p : ℤ} (hp : Prime p) {g : G} (h : Rule p g) :
    signAt p = parity g := by
  have hm := (rays_one hp h 1).2
  rw [pow_one,(height_init g).2] at hm
  unfold signAt
  omega

theorem trace_correction (g : G) (k : ℕ) :
    traceAt g (k+2) - parity g * traceAt g k = -paint (baseAt g (k+2)) ∧
    heightAt g (k+2) - parity g * heightAt g k = 1 + parity (baseAt g (k+2)) := by
  have hv : paint e = -2 ∧ parity e = 1 ∧ paint (true,0) = 0 ∧ parity (true,0) = -1 ∧
      paint (false,1) = 1 ∧ parity (false,1) = 1 := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hv
  rcases joint_values g with ⟨ht,hp⟩|⟨ht,hp⟩|⟨ht,hp⟩
  · norm_num [traceAt,heightAt,baseAt,ht,hp,h1,h2]
  · by_cases hk : 2 ∣ k
    · have hi : 2 ∣ k+2 := by omega
      norm_num [traceAt,heightAt,baseAt,ht,hp,mirrorAt,alternate,hk,hi,h1,h2]
    · have hi : ¬ 2 ∣ k+2 := by omega
      norm_num [traceAt,heightAt,baseAt,ht,hp,mirrorAt,alternate,hk,hi,h3,h4]
  · by_cases hk : 3 ∣ k+2
    · simp [traceAt,heightAt,baseAt,ht,hp,turnAt,wheel,hk,h1,h2]
      split_ifs <;> omega
    · simp [traceAt,heightAt,baseAt,ht,hp,turnAt,wheel,hk,h5,h6]
      split_ifs <;> omega

theorem raw_correction {p : ℤ} (hp : Prime p) {g : G} (h : Rule p g) (k : ℕ) :
    corrected A p k - corrected B p k = -2*paint (baseAt g (k+1)) ∧
    corrected A p k + 2*corrected B p k = 2*(1+parity (baseAt g (k+1))) := by
  cases k with
  | zero =>
    obtain ⟨ha,hb⟩ := rays_one hp h 1
    rw [pow_one,(trace_init g).2] at ha
    rw [pow_one,(height_init g).2] at hb
    have hx := six_cases ⟨1,by decide⟩ g
    change parity (power g 1) = parity (baseAt g 1) ∧ paint (power g 1) = paint (baseAt g 1) at hx
    have hg : ∀ a : G, power a 1 = a := by simp only [G,Prod.forall]; decide
    rw [hg] at hx
    rw [corrected,corrected,Nat.zero_add,←hx.1,←hx.2,←diff,←mass,ha,hb]
    constructor <;> ring
  | succ k =>
    obtain ⟨ht,hu⟩ := trace_correction g k
    have hd := (rays_one hp h (k+2)).1
    have hm := (rays_one hp h (k+2)).2
    have hd' := (rays_one hp h k).1
    have hm' := (rays_one hp h k).2
    unfold diff at hd hd'
    unfold mass at hm hm'
    rw [corrected,corrected,sign_at hp h]
    constructor
    · linear_combination hd - parity g * hd' + 2*ht
    · linear_combination hm - parity g * hm' + 2*hu

theorem corrected_histogram {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (c : G) :
    twiceHistogram (corrected A p k) (corrected B p k) c =
      2 * hits (power (byCylinder p) (k+1)) c := by
  have hi := Nat.prime_iff_prime_int.mp hp
  have hr := first_rule hi (by exact_mod_cast hp.pos) (prime_not23 hp h)
  obtain ⟨ha,hb⟩ := raw_correction hi hr k
  rw [every_level hp.pos,all_hits,powered,twiceHistogram,ha,hb]
  ring

theorem corrected_identity {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) :
    3 * corrected A p k = 2 * hits (power (byCylinder p) (k+1)) e := by
  rw [←corrected_histogram hp h,twiceHistogram,show parity e = 1 from rfl,
    show paint e = -2 from rfl]
  ring

theorem corrected_23 (k : ℕ) :
    corrected A 23 k = 2 ∧ corrected B 23 k = 0 := by
  have hh := exceptional_power 1
  rw [pow_one] at hh
  have hs : signAt 23 = 0 := by rw [signAt,mass,hh.1,hh.2];decide
  cases k with
  | zero => exact hh
  | succ k => simp only [corrected,hs,zero_mul,sub_zero];exact exceptional_power (k+2)

theorem inertia_histogram (k : ℕ) (c : G) :
    twiceHistogram (corrected A 23 k) (corrected B 23 k) c =
      hits e c + hits (true,0) c := by
  rw [(corrected_23 k).1,(corrected_23 k).2]
  revert c
  simp only [G,Prod.forall]
  decide

#print axioms raw_correction
#print axioms corrected_histogram
#print axioms corrected_identity
#print axioms corrected_23
#print axioms inertia_histogram
end FieldTarget.CylinderThesis.Ellipse
