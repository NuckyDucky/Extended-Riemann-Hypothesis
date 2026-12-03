import SexticQuaternionTriples
import Mathlib.Data.Nat.GCD.BigOperators

namespace PrimeHorn.Triples
noncomputable section
open Finset FieldTarget SuperZetaResearch.LiuComparison
open private standardTrace_values from PrimeHornFrobeniusCountBound
open scoped Classical

/-- Distinct primes on opposite sides make their products coprime. The
raw log sum is zero exactly when both sets of active primes are empty. -/
theorem prime_log_equality (C G : Finset ℕ)
    (hc : ∀ p ∈ C, p.Prime) (hg : ∀ p ∈ G, p.Prime) (dis : Disjoint C G) :
    (∑ p ∈ C, Real.log p) - 2*(∑ p ∈ G, Real.log p) = 0 ↔ C=∅ ∧ G=∅ := by
  constructor
  · intro H
    let A := ∏ p ∈ C, p
    let B := ∏ p ∈ G, p
    have ap : 0 < A := prod_pos (fun p hp => (hc p hp).pos)
    have bp : 0 < B := prod_pos (fun p hp => (hg p hp).pos)
    have cv (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
        Real.log ((∏ p ∈ s, p : ℕ):ℝ) = ∑ p ∈ s, Real.log p := by
      rw [Nat.cast_prod,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero)]
    have hlog : Real.log (A:ℝ) = Real.log ((B^2:ℕ):ℝ) := by
      rw [Nat.cast_pow,Real.log_pow]
      change Real.log ((∏ p ∈ C,p : ℕ):ℝ) = _*Real.log ((∏ p ∈ G,p : ℕ):ℝ)
      rw [cv C hc,cv G hg]
      push_cast
      linarith
    have eq : A=B^2 := by
      have apos : (0:ℝ) < (A:ℝ) := by exact_mod_cast ap
      have bpos : (0:ℝ) < ((B^2:ℕ):ℝ) := by exact_mod_cast pow_pos bp 2
      have e := Real.log_injOn_pos (Set.mem_Ioi.mpr apos) (Set.mem_Ioi.mpr bpos) hlog
      exact_mod_cast e
    have cop : A.Coprime B := Nat.coprime_prod_left_iff.mpr fun p hp =>
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (hc p hp) (hg q hq)).mpr (fun e => Finset.disjoint_left.mp dis hp (e ▸ hq))
    have cp := cop.pow_right 2
    rw [eq] at cp
    have one : B^2=1 := by simpa [Nat.Coprime] using cp
    have ae : A=1 := eq.trans one
    have be : B=1 := by nlinarith
    constructor
    · apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have dvd : p ∣ A := Finset.dvd_prod_of_mem id hp
      rw [ae] at dvd
      exact (hc p hp).not_dvd_one dvd
    · apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have dvd : p ∣ B := Finset.dvd_prod_of_mem id hp
      rw [be] at dvd
      exact (hg p hp).not_dvd_one dvd
  · rintro ⟨rfl,rfl⟩; simp

theorem actual_log_zero_iff (P : PlaceChoices) (s : Finset ℕ) :
    (∑ p ∈ s, discriminant23PrimeLogWeight p) = 0 ↔ ∀ p ∈ s, signedPrimeCoefficient P p = 0 := by
  let C := s.filter (fun p => signedPrimeCoefficient P p=1)
  let G := s.filter (fun p => signedPrimeCoefficient P p= -2)
  have three (p : ℕ) : signedPrimeCoefficient P p = 1 ∨ signedPrimeCoefficient P p = -2 ∨
      signedPrimeCoefficient P p = 0 := by
    by_cases h : p.Prime ∧ p ≠ 23
    · rcases standardTrace_values (readStep (paintedPath (sexticStep P) p)
        (paintedPath (sexticStep P) (p+1))) with e | e | e <;>
        norm_num [signedPrimeCoefficient,h,decodedPrimeTrace,e]
    · simp [signedPrimeCoefficient,h]
  have pr (p : ℕ) (hn : signedPrimeCoefficient P p ≠ 0) : p.Prime := by
    by_contra h; simp [signedPrimeCoefficient,h] at hn
  have dis : Disjoint C G := Finset.disjoint_left.mpr (by
    intro p hp hg
    linarith [(mem_filter.mp hp).2,(mem_filter.mp hg).2])
  have hh := prime_log_equality C G
    (fun p hp => pr p (by rw [(mem_filter.mp hp).2]; norm_num))
    (fun p hp => pr p (by rw [(mem_filter.mp hp).2]; norm_num)) dis
  have total : (∑ p ∈ s, discriminant23PrimeLogWeight p) =
      (∑ p ∈ C, Real.log p)-2*(∑ p ∈ G, Real.log p) := by
    dsimp [C,G]
    rw [sum_filter,sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [← signedPrimeCoefficient_mul_log P]
    rcases three p with e | e | e <;> norm_num [e]
  rw [total,hh]
  constructor
  · rintro ⟨c,g⟩ p hp
    rcases three p with e | e | e
    · have h : p ∈ C := mem_filter.mpr ⟨hp,e⟩
      simp [c] at h
    · have h : p ∈ G := mem_filter.mpr ⟨hp,e⟩
      simp [g] at h
    · exact e
  · intro h
    constructor <;> apply eq_empty_iff_forall_notMem.mpr <;> intro p hp <;>
      linarith [(mem_filter.mp hp).2,h p (mem_filter.mp hp).1]
end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.prime_log_equality
#print axioms PrimeHorn.Triples.actual_log_zero_iff
