import DeterminantBudget
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Prime powers retained by the two oriented turns

An integer x represents a finite set of signs if its residue modulo each
selected prime power is the corresponding sign. The two eigenvalues x−1
and x+1 of the symmetric matrix separate the signs. All prime powers
survive in its determinant. The estimate applies to *any* representative.
-/

namespace FieldTarget.TurnDeterminant

def sign (b : Bool) : ℤ := if b then 1 else -1

def Codes (S : Finset ℕ) (tag : ℕ → Bool) (e : ℕ → ℕ) (x : ℤ) : Prop :=
  ∀ p ∈ S, (p : ℤ) ^ e p ∣ x - sign (tag p)

def Both (S : Finset ℕ) (tag : ℕ → Bool) : Prop :=
  (∃ p ∈ S, tag p = true) ∧ (∃ q ∈ S, tag q = false)

def rotor (x : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![x, 1; 1, x]

theorem det_rotor (x : ℤ) : (rotor x).det = x ^ 2 - 1 := by
  simp [rotor, Matrix.det_fin_two_of, pow_two]

variable (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (tag : ℕ → Bool) (e : ℕ → ℕ)

include hp in
theorem exists_code : ∃ x : ℤ, Codes S tag e x ∧ 2 * |x| ≤ ∏ p ∈ S, (p : ℤ) ^ e p := by
  let a (p : ℕ) : ℕ := if tag p then 2 else 0
  let m (p : ℕ) := p ^ e p
  have hm : ∀ p ∈ S, m p ≠ 0 := fun p h => pow_ne_zero _ (hp p h).ne_zero
  have hc : Set.Pairwise (↑S) (fun p q => Nat.Coprime (m p) (m q)) :=
    fun p h q h' hne => Nat.coprime_pow_primes _ _ (hp p h) (hp q h') hne
  let r := Nat.chineseRemainderOfFinset a m S hm hc
  let x := (r.val : ℤ) - 1
  let M := ∏ p ∈ S, (p : ℤ) ^ e p
  have hx : Codes S tag e x := by
    intro p h
    have hd := (r.property p h).symm.dvd
    have he : x - sign (tag p) = (r.val : ℤ) - a p := by
      unfold x sign a
      cases tag p <;> norm_num
      ring
    rw [he]
    simpa only [m, Nat.cast_pow] using hd
  have hl : -1 ≤ x := by unfold x; omega
  have hu : (r.val : ℤ) < M := by
    have hlt : r.val < ∏ p ∈ S, m p := Nat.chineseRemainderOfFinset_lt_prod a m hm hc
    unfold M
    unfold m at hlt
    exact_mod_cast hlt
  have hM : ∀ p ∈ S, (p : ℤ) ^ e p ∣ M :=
    fun p h => Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ) ^ e q) h
  have hxM : x < M := by unfold x; omega
  by_cases hi : M < 2 * x
  · refine ⟨x - M, ?_, by rw [abs_of_neg (by omega : x - M < 0)]; omega⟩
    intro p h
    rw [sub_right_comm]
    exact dvd_sub (hx p h) (hM p h)
  by_cases lo : 2 * x < -M
  · refine ⟨x + M, ?_, by rw [abs_of_nonneg (by omega : 0 ≤ x + M)]; omega⟩
    intro p h
    rw [add_sub_right_comm]
    exact dvd_add (hx p h) (hM p h)
  exact ⟨x, hx, by rw [abs_eq_max_neg]; omega⟩

variable {S tag e} {x : ℤ}

include hp in
theorem code_iff_congr (hx : Codes S tag e x) (y : ℤ) :
    Codes S tag e y ↔ (∏ p ∈ S, (p : ℤ) ^ e p) ∣ y - x := by
  constructor
  · intro hy
    apply DeterminantBudget.prod_dvd S hp e
    intro p h
    simpa using dvd_sub (hy p h) (hx p h)
  · intro h p hs
    have hd := (Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ) ^ e q) hs).trans h
    exact (show y - x + (x - sign (tag p)) = y - sign (tag p) by ring) ▸
      dvd_add hd (hx p hs)

include hp in
theorem side_prod_dvd (hx : Codes S tag e x) (b : Bool) :
    (∏ p ∈ S.filter (fun p => tag p = b), (p : ℤ) ^ e p) ∣ x - sign b := by
  apply DeterminantBudget.prod_dvd _ (fun p h => hp p (Finset.mem_filter.mp h).1) e
  intro p h
  obtain ⟨hs, ht⟩ := Finset.mem_filter.mp h
  rw [← ht]
  exact hx p hs

theorem prime_pow_dvd_det (hx : Codes S tag e x) :
    ∀ p ∈ S, (p : ℤ) ^ e p ∣ (rotor x).det := by
  intro p h
  have he : (rotor x).det = (x - sign (tag p)) * (x + sign (tag p)) := by
    rw [det_rotor]
    unfold sign
    cases tag p <;> norm_num <;> ring
  rw [he]
  exact dvd_mul_of_dvd_left (hx p h) _

include hp in
theorem prod_dvd_det (hx : Codes S tag e x) :
    (∏ p ∈ S, (p : ℤ) ^ e p) ∣ (rotor x).det :=
  DeterminantBudget.prod_dvd S hp e (prime_pow_dvd_det hx)

variable (h2 : ∀ p ∈ S, 2 < p) (he : ∀ p ∈ S, 0 < e p) (hb : Both S tag)

include h2 he hb in
theorem det_pos (hx : Codes S tag e x) : 0 < (rotor x).det := by
  have hh : x ≤ -2 ∨ 2 ≤ x := by
    by_contra h
    have eq : ∀ p ∈ S, x = sign (tag p) := by
      intro p h'
      have hd := (dvd_pow_self (p : ℤ) (he p h').ne').trans (hx p h')
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have := h2 p h'
      unfold sign
      split <;> omega
    obtain ⟨⟨p, hs, ht⟩, q, hs', ht'⟩ := hb
    have := (eq p hs).symm.trans (eq q hs')
    simp [sign, ht, ht'] at this
  rw [det_rotor]
  rcases hh with h | h <;> nlinarith

include hp h2 he hb in
theorem square_lower (hx : Codes S tag e x) :
    (∏ p ∈ S, (p : ℤ) ^ e p) + 1 ≤ x ^ 2 := by
  have hd := det_pos h2 he hb hx
  have h := DeterminantBudget.prod_le_abs S hp e hd.ne' (prime_pow_dvd_det hx)
  rw [abs_of_pos hd, det_rotor] at h
  omega

include hp h2 he hb in
theorem log_lower (hx : Codes S tag e x) :
    ∑ p ∈ S, (e p : ℝ) * Real.log p < 2 * Real.log |(x : ℝ)| := by
  have hd := det_pos h2 he hb hx
  have hd' : 0 < ((rotor x).det : ℝ) := by exact_mod_cast hd
  have h := DeterminantBudget.weighted_log_le S hp e hd.ne' (prime_pow_dvd_det hx)
  rw [abs_of_pos hd'] at h
  have ht : ((rotor x).det : ℝ) < (x : ℝ) ^ 2 := by
    rw [det_rotor]
    push_cast
    linarith
  have hlog := h.trans_lt (Real.log_lt_log hd' ht)
  simpa only [Real.log_pow, Nat.cast_ofNat, Real.log_abs] using hlog

end FieldTarget.TurnDeterminant

#print axioms FieldTarget.TurnDeterminant.det_rotor
#print axioms FieldTarget.TurnDeterminant.exists_code
#print axioms FieldTarget.TurnDeterminant.code_iff_congr
#print axioms FieldTarget.TurnDeterminant.side_prod_dvd
#print axioms FieldTarget.TurnDeterminant.prime_pow_dvd_det
#print axioms FieldTarget.TurnDeterminant.prod_dvd_det
#print axioms FieldTarget.TurnDeterminant.det_pos
#print axioms FieldTarget.TurnDeterminant.square_lower
#print axioms FieldTarget.TurnDeterminant.log_lower
