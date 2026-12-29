import EllipsePaint
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.HelixSign29
open S3Windows

theorem mass_of_rule {p : ℤ} (hp : Prime p) {g : G} (h : Rule p g) :
    mass p = 2*(1+parity g) := by
  simpa only [pow_one,(height_init g).2] using (rays_one hp h 1).2

theorem residue_iff_nonquiet {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) :
    (∃ r : ZMod p, r^2-r+6 = 0) ↔ ¬ quiet p := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  rw [quiet_iff p hp.pos]
  by_cases h2 : p = 2
  · subst p
    have h : mass 2 = 4 := by
      rw [mass_of_rule (by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two : Prime (2:ℤ)) (from_other two_balance)]
      decide
    exact iff_of_true ⟨0,by decide⟩ (by norm_num [h])
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 2 h2
  have hnd : ¬ (p:ℤ) ∣ 2 := by
    have hn : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact_mod_cast hn
  have root : (∃ r : ZMod p, r^2-r+6 = 0) ↔ ¬ Inert p := by
    unfold Inert
    push Not
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨(ZMod.cast (2*r-1) : ℤ),?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow,
        ZMod.intCast_zmod_cast, Int.cast_ofNat]
      linear_combination 4*hr
    · rintro ⟨t,ht⟩
      have ht' := (ZMod.intCast_zmod_eq_zero_iff_dvd (t^2+23) p).mpr ht
      push_cast at ht'
      let r := (1+(t : ZMod p))/2
      have he : 2*r-1 = (t : ZMod p) := by
        unfold r
        rw [mul_comm,div_mul_cancel₀ _ htwo]
        ring
      refine ⟨r,?_⟩
      apply mul_left_cancel₀ (mul_ne_zero htwo htwo)
      rw [mul_zero,show 2*2*(r^2-r+6) = (2*r-1)^2+23 by ring,he]
      exact ht'
  rw [root]
  constructor
  · intro h
    unfold Inert at h
    push Not at h
    obtain ⟨t,ht⟩ := h
    rcases isotropic_rep hpr (by exact_mod_cast hp.pos) hnd ht with
      ⟨⟨x,y⟩,ha⟩|⟨⟨x,y⟩,hb⟩
    · rw [mass_of_rule hpr (from_principal (principal_balance hpr hnd (prime_not23 hp h23) ha))]
      decide
    · rw [mass_of_rule hpr (from_other (other_balance hpr hnd (prime_not23 hp h23) hb))]
      decide
  · intro h hi
    apply h
    rw [mass_of_rule hpr (from_inert hpr hnd hi)]
    decide

#print axioms mass_of_rule
#print axioms residue_iff_nonquiet
end FieldTarget.CylinderThesis.Ellipse.HelixSign29
end
