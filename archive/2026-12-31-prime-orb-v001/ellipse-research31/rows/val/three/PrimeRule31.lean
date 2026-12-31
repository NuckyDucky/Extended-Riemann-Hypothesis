import DirectDescent31

noncomputable section
namespace E31.DirectForcing
open E31.Eps FieldTarget.CylinderThesis.Ellipse
local instance fact23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem blocked_sign {d : ℕ} (hd : Orbit.blocked d) : epsilon (mn d) = -1 := by
  have hns := (Orbit.obstruction_iff d).mpr hd
  have he : ¬IsSquare (((mn d:ℕ):ℤ):ZMod 23) := by
    rw [mn_cast]
    rintro ⟨u,hu⟩
    exact hns ⟨u,by rw [pow_two]; exact hu.symm⟩
  rw [epsilon_eq,(legendreSym.eq_neg_one_iff 23).mpr he]
  norm_num

theorem not_ramified {d : ℕ} (h : ¬11 ∣ d) : ¬23 ∣ mn d := by
  have ht : ∀ i : Fin 11, i.val ≠ 0 → (2:ZMod 23)^i.val-1 ≠ 0 := by decide +kernel
  have he : (Orbit.M d : ZMod 23) ≠ 0 := by
    rw [Orbit.orbit]
    exact ht ⟨d%11,by omega⟩ (show d%11 ≠ 0 by omega)
  rw [← mn_cast, Int.cast_natCast, Ne,ZMod.natCast_eq_zero_iff] at he
  exact he

theorem good_sign {d : ℕ} (h : ¬11 ∣ d) (hb : ¬Orbit.blocked d) : epsilon (mn d) = 1 := by
  have hx : Orbit.square23 (Orbit.M d) := of_not_not (fun hn => hb ((Orbit.obstruction_iff d).mp hn))
  have he : IsSquare (((mn d:ℕ):ℤ):ZMod 23) := by
    rw [mn_cast]
    obtain ⟨u,hu⟩ := hx
    exact ⟨u, by rw [← pow_two]; exact hu.symm⟩
  have hn : (((mn d:ℕ):ℤ):ZMod 23) ≠ 0 := by
    rw [Int.cast_natCast, Ne,ZMod.natCast_eq_zero_iff]
    exact not_ramified h
  rw [epsilon_eq,(legendreSym.eq_one_iff 23 hn).mpr he]
  norm_num

theorem good_top {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬Orbit.blocked n := by
  intro hb
  obtain ⟨p,hp,hi,hv⟩ := E31.ValWitness.exists_prime (mn_pos hn) (blocked_sign hb)
  exact Nat.not_odd_iff_even.mpr (inert_even (mn_pos hn) hp hi hr) hv

private theorem unique_odd {p q d : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hq : q.Prime) (hd : 0 < d) (hr : represented (mn (d*q)))
    (ho : Odd (multiplicity p (mn d))) : p = q := by
  have h := (force hp hi hd ho (Nat.mul_pos hd hq.pos) (dvd_mul_right d q) hr).1
  rw [Nat.mul_div_cancel_left _ hd] at h
  exact ((Nat.dvd_prime hq).mp (odd_dvd h)).resolve_left hp.ne_one

/-- A prime quotient of the exponent detects exactly the odd inert contribution. -/
theorem prime_rule {d q : ℕ} (hd : 0 < d) (hq : q.Prime)
    (hr : represented (mn (d*q))) :
    Orbit.blocked d ↔ epsilon q = -1 ∧ q ∣ mn d := by
  constructor
  · intro hb
    obtain ⟨p,hp,hi,hv⟩ := E31.ValWitness.exists_prime (mn_pos hd) (blocked_sign hb)
    have he := unique_odd hp hi hq hd hr hv
    rw [← he]
    exact ⟨hi,odd_dvd hv⟩
  · rintro ⟨hi,hqM⟩
    by_contra hb
    have hn : ¬11 ∣ d := fun h => no_eleven (Nat.mul_pos hd hq.pos) hr (dvd_trans h (dvd_mul_right _ _))
    have hs : epsilon (mn d*q) = -1 := by rw [epsilon_mul, good_sign hn hb,hi,one_mul]
    obtain ⟨p,hp,hpi,hv⟩ := E31.ValWitness.exists_prime (Nat.mul_pos (mn_pos hd) hq.pos) hs
    have hm : multiplicity p (mn d*q) = multiplicity p (mn d) + multiplicity p q := by
      rw [← Nat.factorization_def _ hp,Nat.factorization_mul (mn_pos hd).ne' hq.ne_zero,
        ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp]
      rfl
    rw [hm] at hv
    by_cases he : p = q
    · subst p
      rw [← valuation_lift hq (inert_odd hq hi) hd hq.pos hqM] at hv
      exact Nat.not_odd_iff_even.mpr (inert_even (mn_pos (Nat.mul_pos hd hq.pos)) hq hi hr) hv
    · have hnd : ¬p ∣ q := fun h => he (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
      rw [multiplicity_eq_zero_of_not_dvd hnd,add_zero] at hv
      exact he (unique_odd hp hpi hq hd hr hv)

private theorem seven_negative : epsilon 7 = -1 := by
  change (E31.Eps.diff 7:ℝ) = -1
  norm_num [E31.Eps.diff,pref,table]

theorem no_three {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬3 ∣ n := by
  intro h3
  have hv : Odd (multiplicity 7 (mn 3)) := by
    rw [show multiplicity 7 (mn 3) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)]
    exact odd_one
  have h21 := (force (by decide : Nat.Prime 7) seven_negative (by decide : 0 < 3) hv hn h3 hr).2
  obtain ⟨t,rfl⟩ := h21
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hgood := good_top hn hr
  have hn11 := no_eleven hn hr
  have h7 : ¬Orbit.blocked (7*t) := by
    intro hb
    have hrep : represented (mn (7*t*3)) := by rw [show 7*t*3 = 7*3*t by ring]; exact hr
    have he := ((prime_rule (Nat.mul_pos (by decide) ht) (by decide : Nat.Prime 3) hrep).mp hb).1
    change (E31.Eps.diff 3:ℝ) = -1 at he
    norm_num [E31.Eps.diff,pref,table] at he
  have h3t : Orbit.blocked (3*t) := by
    have hrep : represented (mn (3*t*7)) := by rw [show 3*t*7 = 7*3*t by ring]; exact hr
    have hdiv : 7 ∣ mn (3*t) := (order_dvd 7 _).mp
      (dvd_trans ((order_dvd 7 3).mpr (by decide)) (dvd_mul_right _ _))
    exact (prime_rule (Nat.mul_pos (by decide) ht) (by decide : Nat.Prime 7) hrep).mpr ⟨seven_negative,hdiv⟩
  unfold Orbit.blocked at hgood h7 h3t
  omega

theorem no_ten {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬10 ∣ n := by
  intro hd
  have hi : epsilon 11 = -1 := by
    change (E31.Eps.diff 11:ℝ) = -1
    norm_num [E31.Eps.diff,pref,table]
  have hv : Odd (multiplicity 11 (mn 10)) := by
    rw [show multiplicity 11 (mn 10) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)]
    exact odd_one
  exact no_eleven hn hr (dvd_trans (dvd_mul_right _ _) (force (by decide) hi (by decide) hv hn hd hr).2)

theorem full_exclusions {n : ℕ} (hn : 0 < n)
    (h : ∃ x y : ℤ, x^2+x*y+6*y^2 = (2:ℤ)^n-1 ∨ 2*x^2+x*y+3*y^2 = (2:ℤ)^n-1) :
    ¬3 ∣ n ∧ ¬4 ∣ n ∧ ¬10 ∣ n ∧ ¬11 ∣ n ∧ ¬23 ∣ (2^n-1:ℕ) := by
  have hr : represented (mn n) := by
    obtain ⟨x,y,hx|hy⟩ := h
    · exact Or.inl ⟨x,y,by rw [mn_cast]; exact hx⟩
    · exact Or.inr ⟨x,y,by rw [mn_cast]; exact hy⟩
  exact ⟨no_three hn hr,no_four hn hr,no_ten hn hr,no_eleven hn hr,not_ramified (no_eleven hn hr)⟩

#print axioms good_sign
#print axioms good_top
#print axioms prime_rule
#print axioms no_three
#print axioms no_ten
#print axioms full_exclusions
end E31.DirectForcing
