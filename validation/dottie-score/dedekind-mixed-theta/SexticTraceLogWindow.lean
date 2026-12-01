import SexticTracePrime

/-! The discrepancy between the common logarithmic denominator and the unweighted
dyadic three-cycle log sum comes entirely from primes at most sqrt M. -/

namespace SuperZetaResearch.LiuComparison

open Nat Finset
open SuperZetaResearch.Discriminant23SplitMass

open scoped Classical in
noncomputable def threeCycleBand (M : ℕ) : Finset ℕ :=
  (primesLE M).filter (fun p => M<2*p ∧ sexticPrimeCodeCount p=0)

private theorem primes_of_5382 {p : ℕ} (hp : p.Prime) (h : p ∣ 5382) : p≤23 := by
  have hf : (5382:ℕ)=2*(3*(3*(13*23))) := by decide
  rw [hf] at h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0<3) h
    omega
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0<3) h
    omega
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by decide : 0<13) h
    omega
  exact Nat.le_of_dvd (by decide) h

private theorem band_factorization {M : ℕ} (hm : 529≤M) :
    ∃ E : ℕ, 0<E ∧ E≤M^M.sqrt ∧
      sexticTraceGcd M=(∏ p ∈ threeCycleBand M,p)*E := by
  classical
  let G := sexticTraceGcd M
  have hg : 0<G := clearedWindowGcd_pos _ _
  have hd : G ∣ lcmUpto M := clearedWindowGcd_dvd _ _
  have hMz : M≠0 := by omega
  have hsub : G.primeFactors ⊆ primesLE M := by
    rw [← primeFactors_lcmUpto]
    exact primeFactors_mono hd (lcmUpto_ne_zero _)
  let small := G.primeFactors.filter (fun p => ¬M<2*p)
  let E := ∏ p ∈ small,p^(G.factorization p)
  have hs (p : ℕ) (h : p∈small) : p∈Icc 1 M.sqrt := by
    obtain ⟨hp,hle⟩ := mem_filter.mp h
    have hprime := prime_of_mem_primeFactors hp
    refine mem_Icc.mpr ⟨hprime.one_le,?_⟩
    by_contra! hbig
    have he := sexticTraceGcd_middle hprime (by omega) (Nat.sqrt_lt.mp hbig)
      (dvd_of_mem_primeFactors hp)
    have hle23 := primes_of_5382 hprime he
    have h23 : 23 ≤ M.sqrt := Nat.le_sqrt.mpr hm
    omega
  have hfactor (p : ℕ) (h : p∈G.primeFactors) : p^(G.factorization p)≤M := by
    have hle := ((factorization_le_iff_dvd hg.ne' (lcmUpto_ne_zero M)).mpr hd) p
    rw [factorization_lcmUpto M (prime_of_mem_primeFactors h)] at hle
    exact (Nat.pow_le_pow_right (pos_of_mem_primeFactors h) hle).trans (pow_log_le_self _ hMz)
  have hcard : small.card ≤ M.sqrt := by
    simpa using card_le_card (show small ⊆ Icc 1 M.sqrt by intro p h; exact hs p h)
  have hepos : 0<E := prod_pos fun p h => pow_pos (pos_of_mem_primeFactors (mem_filter.mp h).1) _
  have hE : E≤M^M.sqrt := calc
    E ≤ M^small.card := Finset.prod_le_pow_card small _ M fun p h => hfactor p (mem_filter.mp h).1
    _ ≤ M^M.sqrt := Nat.pow_le_pow_right (by omega) hcard
  have hset : G.primeFactors.filter (fun p => M<2*p) = threeCycleBand M := by
    ext p
    simp only [threeCycleBand,mem_filter]
    constructor
    · rintro ⟨h,hw⟩
      have hp := prime_of_mem_primeFactors h
      exact ⟨hsub h,hw,((sexticTraceGcd_window hp (by omega) (by omega)
        (le_of_mem_primesLE (hsub h)) hw).1.mp (dvd_of_mem_primeFactors h))⟩
    · rintro ⟨h,hw,hzero⟩
      have hp := prime_of_mem_primesLE h
      exact ⟨hp.mem_primeFactors ((sexticTraceGcd_window hp (by omega) (by omega)
        (le_of_mem_primesLE h) hw).1.mpr hzero) hg.ne',hw⟩
  have hcount (p : ℕ) (h : p∈threeCycleBand M) : G.factorization p=1 := by
    rw [← hset] at h
    obtain ⟨hp,hw⟩ := mem_filter.mp h
    have hprime := prime_of_mem_primeFactors hp
    have hnot := (sexticTraceGcd_window hprime (by omega) (by omega)
      (le_of_mem_primesLE (hsub hp)) hw).2
    change ¬p^2 ∣ G at hnot
    rw [hprime.pow_dvd_iff_le_factorization hg.ne'] at hnot
    have hpos := (hprime.pow_dvd_iff_le_factorization hg.ne' (k := 1)).mp
      (by simpa using dvd_of_mem_primeFactors hp)
    omega
  refine ⟨E,hepos,hE,?_⟩
  change G=_
  calc
    G = ∏ p ∈ G.primeFactors,p^(G.factorization p) := by
      rw [← prod_factorization_eq_prod_primeFactors, prod_factorization_pow_eq_self hg.ne']
    _ = (∏ p ∈ G.primeFactors.filter (fun p => M<2*p),p^(G.factorization p))*E :=
      (prod_filter_mul_prod_filter_not _ _ _).symm
    _ = _ := by
      rw [hset]
      congr 1
      exact prod_congr rfl fun p h => by rw [hcount p h, pow_one]

theorem sexticTraceGcd_log_window {M : ℕ} (hm : 529≤M) :
    let gap := Real.log (sexticTraceGcd M) - ∑ p ∈ threeCycleBand M, Real.log p
    0≤gap ∧ gap≤(M.sqrt:ℝ)*Real.log M := by
  obtain ⟨E,hE,hbound,hg⟩ := band_factorization hm
  have hpos (p : ℕ) (hp : p∈threeCycleBand M) : 0<p :=
    (prime_of_mem_primesLE (mem_filter.mp hp).1).pos
  have hprod : 0 < ∏ p ∈ threeCycleBand M,p := prod_pos hpos
  have hlog : Real.log (sexticTraceGcd M) =
      (∑ p ∈ threeCycleBand M,Real.log p) + Real.log E := by
    rw [hg,Nat.cast_mul,Real.log_mul (by exact_mod_cast hprod.ne') (by exact_mod_cast hE.ne'),
      Nat.cast_prod,Real.log_prod (by intro p h; exact_mod_cast (hpos p h).ne')]
  have hupper := Real.log_le_log (by exact_mod_cast hE : (0:ℝ)<E)
    (by exact_mod_cast hbound : (E:ℝ)≤(M:ℝ)^M.sqrt)
  rw [Real.log_pow] at hupper
  dsimp only
  rw [hlog,add_sub_cancel_left]
  exact ⟨Real.log_nonneg (by exact_mod_cast hE),hupper⟩

#print axioms sexticTraceGcd_log_window

end SuperZetaResearch.LiuComparison
