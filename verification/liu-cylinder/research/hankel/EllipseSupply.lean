import EllipseRead
import Mathlib.Data.Nat.Prime.Basic

/-!
Any occupied B shell has a prime divisor with the rotating transfer.
The values B(2,y) with odd y avoid any prescribed initial set of primes.
This supplies as many independent turns as desired by integer arithmetic.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

theorem prime_cases {p : ℕ} (hp : Nat.Prime p) :
    Balance p ∨ Principal p ∨ ((¬ (p:ℤ) ∣ 2) ∧ Inert p) ∨ p = 23 := by
  have hi := Nat.prime_iff_prime_int.mp hp
  by_cases h₂ : (p:ℤ) ∣ 2
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
      (by exact_mod_cast h₂)
    subst p
    exact Or.inl two_balance
  by_cases h₃ : p = 23
  · exact Or.inr (Or.inr (Or.inr h₃))
  have h := prime_not23 hp h₃
  by_cases hb : Inert p
  · exact Or.inr (Or.inr (Or.inl ⟨h₂,hb⟩))
  unfold Inert at hb
  push Not at hb
  obtain ⟨t,ht⟩ := hb
  rcases isotropic_rep hi (by exact_mod_cast hp.pos) h₂ ht with ⟨⟨x,y⟩,ha⟩|⟨⟨x,y⟩,hc⟩
  · exact Or.inr (Or.inl (principal_balance hi h₂ h ha))
  · exact Or.inl (other_balance hi h₂ h hc)

theorem divisor_of_B (n : ℕ) (hn : 0 < n) (hb : 0 < reps B n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ Balance p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hne : n ≠ 1 := by
      intro h
      rw [h,Nat.cast_one,shell_one.2] at hb
      omega
    obtain ⟨p,hp,m,he⟩ := Nat.exists_prime_and_dvd hne
    subst n
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hl : m < p*m := by nlinarith [hp.two_le]
    rw [Nat.cast_mul] at hb
    have down (k : ℕ) (hk : 0 < k) (hd : k ∣ m) (h : 0 < reps B k) :
        ∃ q : ℕ, Nat.Prime q ∧ q ∣ p*m ∧ Balance q := by
      obtain ⟨q,hq,hqm,hq'⟩ := ih k (lt_of_le_of_lt (Nat.le_of_dvd hm hd) hl) hk h
      exact ⟨q,hq,dvd_mul_of_dvd_right (hqm.trans hd) p,hq'⟩
    rcases prime_cases hp with h|h|⟨h₂,h⟩|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    · have he := (h m).2
      exact down m hm dvd_rfl (by omega)
    · have hi := Nat.prime_iff_prime_int.mp hp
      rw [(inert_counts hi h₂ h m).2] at hb
      by_cases hpm : p ∣ m
      · obtain ⟨k,hk⟩ := hpm
        have hm' := hm
        rw [hk] at hm'
        rw [hk,Nat.cast_mul,(overlap_count p hi.ne_zero B (B_scale p) _).1] at hb
        exact down k (Nat.pos_of_mul_pos_left hm') (by rw [hk];exact dvd_mul_left k p) hb
      · rw [(overlap_count p hi.ne_zero B (B_scale p) m).2 (by exact_mod_cast hpm)] at hb
        omega
    · subst p
      rw [Nat.cast_ofNat,(counts23 _).2] at hb
      exact down m hm dvd_rfl hb

def oddProduct : ℕ → ℕ
  | 0 => 1
  | k+1 => oddProduct k * (2*k+1)

theorem oddProduct_odd (k : ℕ) : ¬ 2 ∣ oddProduct k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [oddProduct,Nat.prime_two.dvd_mul]
    omega

theorem oddProduct_dvd (j k : ℕ) (h : j < k) : 2*j+1 ∣ oddProduct k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [oddProduct]
    by_cases he : j = k
    · subst j
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem unbounded_turns (K : ℕ) : ∃ p : ℕ, K < p ∧ Nat.Prime p ∧ Balance p := by
  let y := oddProduct K
  let n := 8+2*y+3*y^2
  have hv : (2,(y:ℤ)) ∈ shell B n := by
    change B (2,y) = (n:ℤ)
    unfold n B
    push_cast
    ring
  have hb : 0 < reps B n := by
    unfold reps
    exact_mod_cast (Set.ncard_pos (finB n)).mpr (Set.nonempty_of_mem hv)
  obtain ⟨p,hp,hd,h⟩ := divisor_of_B n (by unfold n;omega) hb
  refine ⟨p,?_,hp,h⟩
  have h₂ : ¬ 2 ∣ n := by
    have ho : ¬ 2 ∣ y := oddProduct_odd K
    have hz : ¬ 2 ∣ y^2 := fun hh => ho (Nat.prime_two.dvd_of_dvd_pow hh)
    unfold n
    omega
  have ho : ¬ 2 ∣ p := fun h => h₂ (h.trans hd)
  by_contra! hle
  have he : p ∣ y := by
    have hj := oddProduct_dvd (p/2) K (by omega)
    rw [show 2*(p/2)+1 = p by omega] at hj
    exact hj
  have h₈ : p ∣ 8 := by
    have hs : p ∣ 2*y+3*y^2 := dvd_add (dvd_mul_of_dvd_right he _)
      (dvd_mul_of_dvd_right (dvd_pow he (by decide : 2 ≠ 0)) _)
    rw [show n = 8+(2*y+3*y^2) by unfold n;ring] at hd
    exact (Nat.dvd_add_iff_left hs).mpr hd
  have hp₂ := hp.dvd_of_dvd_pow (show p ∣ 2^3 from h₈)
  exact h₂ (by rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp₂] at hd; exact hd)

#print axioms prime_cases
#print axioms divisor_of_B
#print axioms unbounded_turns
end FieldTarget.CylinderThesis.Ellipse
