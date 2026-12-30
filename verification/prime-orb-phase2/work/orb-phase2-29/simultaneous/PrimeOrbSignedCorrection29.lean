import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-! A signed Bézout correction with an explicit coefficient bound. -/

namespace PrimeOrb.PrivateResidue
open Finset
variable {I : Type}

theorem gcd_bound (s : Finset I) (a : I → ℤ) {K : ℤ} (hk : 0 ≤ K)
    (ha : ∀ i, |a i| ≤ K) : (↑(s.gcd fun i => (a i).natAbs) : ℤ) ≤ K := by
  by_cases h : ∀ i ∈ s, (a i).natAbs = 0
  · rw [gcd_eq_zero_iff.mpr h, Nat.cast_zero]
    exact hk
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  have e := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Finset.gcd_dvd
    (f := fun i => (a i).natAbs) hi)
  exact (Int.ofNat_le.mpr e).trans (by rw [Int.natCast_natAbs]; exact ha i)

private theorem residue_step {a z K : ℤ} {d : ℕ}
    (hk : 0 ≤ K) (ha : |a| ≤ K) (hd : 0 < (d : ℤ)) (hdK : (d : ℤ) ≤ K)
    (dvd : (↑(a.natAbs.gcd d) : ℤ) ∣ z) (hz : |z| ≤ K * d) :
    ∃ c : ℤ, |c| ≤ K ∧ (d : ℤ) ∣ z - c*a ∧ |z - c*a| ≤ K*d := by
  obtain ⟨k,hkz⟩ := dvd
  have h : z = a*(a.gcdA d * k) + d*((a.gcdB d) * k) := by
    have e := Int.gcd_eq_gcd_ab a d
    rw [Int.gcd_def, Int.natAbs_natCast] at e
    rw [hkz, e]
    ring
  let r := (a.gcdA d * k) % d
  have h0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have h1 : r < d := Int.emod_lt_of_pos _ hd
  have hr : (d : ℤ) ∣ z - r*a := by
    refine ⟨a * ((a.gcdA d * k) / d) + a.gcdB d * k, ?_⟩
    dsimp [r]
    rw [Int.emod_def, h]
    ring
  have hr' : (d : ℤ) ∣ z - (r-d)*a := by
    rw [show z - (r-d)*a = z - r*a + d*a by ring]
    exact dvd_add hr (dvd_mul_right _ _)
  have cap (c : ℤ) (hc : |c| ≤ d) : |c*a| ≤ K*d := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul ha hc (abs_nonneg _) hk
  have hp := abs_le.mp (cap r (abs_le.mpr (by omega)))
  have hn := abs_le.mp (cap (r-d) (abs_le.mpr (by omega)))
  have bz := abs_le.mp hz
  have rd : r - d ≤ 0 := by omega
  by_cases ha0 : 0 ≤ a
  · by_cases hz0 : 0 ≤ z
    · have := mul_nonneg h0 ha0
      exact ⟨r,abs_le.mpr (by omega),hr,abs_le.mpr (by omega)⟩
    · have := mul_nonpos_of_nonpos_of_nonneg rd ha0
      exact ⟨r-d,abs_le.mpr (by omega),hr',abs_le.mpr (by omega)⟩
  · by_cases hz0 : 0 ≤ z
    · have := mul_nonneg_of_nonpos_of_nonpos rd (le_of_not_ge ha0)
      exact ⟨r-d,abs_le.mpr (by omega),hr',abs_le.mpr (by omega)⟩
    · have := mul_nonpos_of_nonneg_of_nonpos h0 (le_of_not_ge ha0)
      exact ⟨r,abs_le.mpr (by omega),hr,abs_le.mpr (by omega)⟩

/-- At every step the allowed residual scales with the gcd of the
remaining dictionary. Keep the correction and the residual target
of the previous step on the same side of zero. -/
theorem correct (s : Finset I) (a : I → ℤ) {K : ℤ} (hk : 0 ≤ K)
    (ha : ∀ i, |a i| ≤ K) (z : ℤ)
    (dvd : (↑(s.gcd fun i => (a i).natAbs) : ℤ) ∣ z)
    (hz : |z| ≤ K * ↑(s.gcd fun i => (a i).natAbs)) :
    ∃ c : I → ℤ, (∀ i, |c i| ≤ K) ∧ (∀ i, i ∉ s → c i = 0) ∧
      ∑ i ∈ s, c i * a i = z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp at dvd
    exact ⟨fun _ => 0, by simp [hk], by simp, by simp [dvd]⟩
  | @insert i s hi ih =>
    let d := s.gcd fun x => (a x).natAbs
    rw [Finset.gcd_insert] at dvd hz
    change (↑((a i).natAbs.gcd d) : ℤ) ∣ z at dvd
    change |z| ≤ K * ↑((a i).natAbs.gcd d) at hz
    have step : ∃ b : ℤ, |b| ≤ K ∧ (d : ℤ) ∣ z - b*a i ∧ |z - b*a i| ≤ K*d := by
      by_cases hd : d = 0
      · rw [hd,Nat.gcd_zero_right,Int.natCast_natAbs] at dvd hz
        by_cases e : a i = 0
        · have h0 : z = 0 := by simpa [e] using dvd
          exact ⟨0,by simpa,by simp [h0],by simp [hd,h0]⟩
        obtain ⟨b,eq⟩ := (show a i ∣ z by simpa using dvd)
        have eb : |b| ≤ K := by
          rw [eq,abs_mul,mul_comm] at hz
          exact le_of_mul_le_mul_right hz (abs_pos.mpr e)
        exact ⟨b,eb,by simp [eq,mul_comm],by simp [hd,eq,mul_comm]⟩
      · have le : ((a i).natAbs.gcd d : ℤ) ≤ (d : ℤ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right _ _)
        exact residue_step hk (ha i) (by omega) (gcd_bound s a hk ha)
          dvd (hz.trans (mul_le_mul_of_nonneg_left le hk))
    obtain ⟨b,hb,hdiv,hres⟩ := step
    obtain ⟨c,hc,hout,hsum⟩ := ih _ hdiv hres
    refine ⟨fun x => if x = i then b else c x, ?_, ?_, ?_⟩
    · intro x
      change |if x = i then b else c x| ≤ K
      split
      · exact hb
      · exact hc x
    · intro x hx
      simp only [mem_insert,not_or] at hx
      simp [hx.1,hout x hx.2]
    · simp only [sum_insert hi, ↓reduceIte]
      have he : (∑ x ∈ s, (if x = i then b else c x) * a x) = ∑ x ∈ s, c x * a x :=
        sum_congr rfl fun x hx => by simp [show x ≠ i from fun e => hi (e ▸ hx)]
      rw [he,hsum]
      ring

end PrimeOrb.PrivateResidue
#print axioms PrimeOrb.PrivateResidue.gcd_bound
#print axioms PrimeOrb.PrivateResidue.correct
