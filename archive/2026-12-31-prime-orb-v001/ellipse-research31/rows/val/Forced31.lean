import Pair31
import ValWitness31
import Orbit31
import Mathlib.NumberTheory.Multiplicity

noncomputable section
namespace E31.Forced
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open E31.Eps

def mn (n : ℕ) : ℕ := 2^n-1
def represented (a : ℕ) : Prop :=
  (∃ x y : ℤ, A (x,y) = a) ∨ (∃ x y : ℤ, B (x,y) = a)

theorem mn_pos {d : ℕ} (hd : 0 < d) : 0 < mn d :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) hd.ne')

theorem mn_cast (d : ℕ) : (mn d : ℤ) = Orbit.M d := by
  unfold mn Orbit.M
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  rfl

theorem odd_dvd {p n : ℕ} (ho : Odd (multiplicity p n)) : p ∣ n := by
  by_contra h
  rw [multiplicity_eq_zero_of_not_dvd h] at ho
  exact Nat.not_odd_zero ho

theorem valuation_lift {p d q : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hq : 0 < q) (hv : p ∣ mn d) :
    multiplicity p (mn (d*q)) = multiplicity p (mn d) + multiplicity p q := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have h2 : ¬p ∣ (2:ℕ)^d := by
    intro hh
    have he := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)
    rcases he with ha|ha
    · exact hp.ne_one ha
    · rw [ha] at hp2
      rw [Nat.odd_iff] at hp2; omega
  have h := Nat.multiplicity_pow_sub_pow hp2 h1 hv h2 hq.ne'
  simpa only [mn,pow_mul,one_pow] using h

/-- The missing p must occur in the quotient, including when p already divides d. -/
theorem odd_quotient {p d n : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hn : 0 < n) (hdn : d ∣ n) (hv : Odd (multiplicity p (mn d)))
    (he : Even (multiplicity p (mn n))) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n := by
  obtain ⟨q,rfl⟩ := hdn
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn
  rw [valuation_lift hp hp2 hd hq (odd_dvd hv)] at he
  have hodd : Odd (multiplicity p q) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at hv ⊢
    omega
  rw [Nat.mul_div_cancel_left _ hd]
  exact ⟨hodd,by rw [mul_comm p d]; exact Nat.mul_dvd_mul_left d (odd_dvd hodd)⟩

theorem odd_inert_zero {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) (j : ℕ) :
    coeff false (p^(2*j+1)) = 0 := by
  induction j with
  | zero => simp [Mass.prime_value hp,hi]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1+1)+1 by omega,Mass.mass_step hp,
      Mass.mass_step hp,ih,pow_succ p (2*j+1+1),epsilon_mul,hi]
    ring

theorem missing_of_odd {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (ho : Odd (multiplicity p a)) : reps A a = 0 ∧ reps B a = 0 := by
  have hc := (Nat.coprime_ordCompl hp ha.ne').pow_left (a.factorization p)
  have he := (multiplicative false).map_mul_of_coprime hc
  rw [Nat.ordProj_mul_ordCompl_eq_self] at he
  obtain ⟨j,hj⟩ := ho
  rw [Nat.factorization_def a hp,hj,odd_inert_zero hp hi,zero_mul] at he
  exact (E31.Pair.mass_zero ha.ne' he).2

theorem inert_even {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (hr : represented a) : Even (multiplicity p a) := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨hA,hB⟩ := missing_of_odd ha hp hi ho
  rcases hr with ⟨x,y,h⟩ | ⟨x,y,h⟩
  · have hc : 0 < (shell A a).ncard := (Set.ncard_pos (finA a)).mpr ⟨(x,y),h⟩
    unfold reps at hA
    omega
  · have hc : 0 < (shell B a).ncard := (Set.ncard_pos (finB a)).mpr ⟨(x,y),h⟩
    unfold reps at hB
    omega

theorem inert_odd {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) : Odd p := by
  apply hp.odd_of_ne_two
  rintro rfl
  change (E31.Eps.diff 2 : ℝ) = -1 at hi
  norm_num [E31.Eps.diff,pref,table] at hi

theorem force {p d n : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hd : 0 < d) (hv : Odd (multiplicity p (mn d)))
    (hn : 0 < n) (hdn : d ∣ n) (hr : represented (mn n)) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n :=
  odd_quotient hp (inert_odd hp hi) hd hn hdn hv (inert_even (mn_pos hn) hp hi hr)

theorem blocked_sign {d : ℕ} (hd : Orbit.blocked d) : epsilon (mn d) = -1 := by
  have hns := (Orbit.obstruction_iff d).mpr hd
  have he : ¬ IsSquare (((mn d:ℕ):ℤ):ZMod 23) := by
    rw [mn_cast]
    rintro ⟨u,hu⟩
    exact hns ⟨u,by rw [pow_two]; exact hu.symm⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [epsilon_eq,(legendreSym.eq_neg_one_iff 23).mpr he]
  norm_num

theorem forced_divisor {d : ℕ} (hd : 0 < d) (hs : epsilon (mn d) = -1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p (mn d)) ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n := by
  obtain ⟨p,hp,hi,hv⟩ := E31.ValWitness.exists_prime (mn_pos hd) hs
  exact ⟨p,hp,hi,hv,fun _ hn hdn hr => force hp hi hd hv hn hdn hr⟩

theorem blocked_forces {d : ℕ} (hd : Orbit.blocked d) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p (mn d)) ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n :=
  forced_divisor (by unfold Orbit.blocked at hd; omega) (blocked_sign hd)

#print axioms forced_divisor
#print axioms blocked_forces
#print axioms valuation_lift
#print axioms odd_quotient
#print axioms inert_even
#print axioms force
#print axioms blocked_sign
end E31.Forced


