import HelixRealize
import HelixFirst

/-! Every residual color on the 2, 3, 29 grid can be constructed using
the primes 13 and 59. Count distinct profiles, keeping the residual color. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing

theorem turn13 : Balance 13 := by
  have h : 0 < reps B (13:ℕ) := by
    change 0 < reps B 13
    rw [seeds.2.1]
    decide
  obtain ⟨p,hp,hq,hb⟩ := divisor_of_B 13 (by decide) h
  have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hq
  subst p
  exact hb

def core (b c : ℕ) : ℤ := 59^(b-1)*13^(c-1)

theorem core_read {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    0 < core b c ∧ free axes (core b c) ∧
    mass (core b c) = 2*(b:ℤ)*c ∧ diff (core b c) = 2*(b:ℤ)*chi c := by
  have hp := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59)
  have hv := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)
  have h : ¬ (59:ℤ) ∣ 13^(c-1) :=
    fun he => (show ¬ (59:ℤ) ∣ 13 by decide) (hp.dvd_of_dvd_pow he)
  have hd := ray hv.ne_zero turn13 hv.not_dvd_one (c-1)
  have hm := mass_ray hv.ne_zero turn13 hv.not_dvd_one (c-1)
  rw [one_read.1,mul_one,← chi_succ,Nat.sub_add_cancel hc] at hd
  rw [one_read.2,mul_one] at hm
  norm_num only [Nat.cast_ofNat] at hd hm
  obtain ⟨h₁,h₂⟩ := powers59 h (b-1)
  unfold core
  refine ⟨by positivity,?_,?_,?_⟩
  · intro p hpp hw
    have hq := Nat.prime_iff_prime_int.mp (member axes_ok hpp).1
    rcases hq.dvd_or_dvd hw with h'|h'
    · exact (fresh axes_ok).1 p hpp (hq.dvd_of_dvd_pow h')
    · exact fresh13.1 p hpp (hq.dvd_of_dvd_pow h')
  · rw [h₁,hm,show (((b-1:ℕ):ℤ)+1) = b by omega,show (((c-1:ℕ):ℤ)+1) = c by omega]
    ring
  · rw [h₂,hd,show (((b-1:ℕ):ℤ)+1) = b by omega]
    ring

abbrev State := Row × ℤ
def colors (u : ℕ) : List ℤ :=
  ((divisors u).map fun b : ℕ => 2*(b:ℤ)*chi (u/b)).dedup

def states : List State :=
  (rows 54).flatMap fun r => (colors r.2.2.2).map fun s => (r,s)

theorem mem_colors {u : ℕ} (hu : 0 < u) {s : ℤ} :
    s ∈ colors u ↔ ∃ b c : ℕ, b*c = u ∧ 2*(b:ℤ)*chi c = s := by
  rw [colors,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨b,h,rfl⟩
    simp [divisors] at h
    exact ⟨b,u/b,Nat.mul_div_cancel' h.2.2,rfl⟩
  · rintro ⟨b,c,rfl,rfl⟩
    have hb := Nat.pos_of_mul_pos_right hu
    exact ⟨b,divisor_mem hb (Nat.pos_of_mul_pos_left hu),by rw [Nat.mul_div_cancel_left _ hb]⟩

theorem mem_states {s : State} :
    s ∈ states ↔ s.1 ∈ rows 54 ∧ s.2 ∈ colors s.1.2.2.2 := by
  rcases s with ⟨r,v⟩
  simp [states]

theorem row_data {r : Row} (hr : r ∈ rows 54) :
    0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2.1 ∧ 0 < r.2.2.2 ∧
      r.1*r.2.1*r.2.2.1*r.2.2.2 = 54 := by
  have h : (rows 54).all (fun t => decide (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧
      0 < t.2.2.2 ∧ t.1*t.2.1*t.2.2.1*t.2.2.2 = 54)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) r hr)

theorem state_count : states.length = 140 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem state_unique : states.Nodup := by decide +kernel

#print axioms core_read
#print axioms mem_states
#print axioms state_count
#print axioms state_unique
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
