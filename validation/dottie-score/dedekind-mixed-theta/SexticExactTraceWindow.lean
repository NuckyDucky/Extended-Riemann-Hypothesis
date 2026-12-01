import SexticTraceAverage

/-! Extract the exact dyadic prime product from the cleared trace coefficients.
The lower half of the denominator removes every extraneous prime power. -/

namespace SuperZetaResearch.LiuComparison

open Nat Finset
open SuperZetaResearch.Discriminant23SplitMass
open scoped Classical

/-- Remove all prime powers supported on the lower half of the denominator. -/
def upperWindowPart (M N : ℕ) : ℕ :=
  N / Nat.gcd N (lcmUpto (M / 2) ^ 2)

theorem upperWindowPart_valuation {M N p : ℕ} (hN : N ∣ lcmUpto M) (hp : p.Prime) :
    (upperWindowPart M N).factorization p = if M < 2*p then N.factorization p else 0 := by
  have hn := (pos_of_dvd_of_pos hN (lcmUpto_pos M)).ne'
  have hle := ((factorization_le_iff_dvd hn (lcmUpto_ne_zero M)).mpr hN) p
  rw [factorization_lcmUpto M hp] at hle
  rw [upperWindowPart, factorization_div (Nat.gcd_dvd_left _ _),
    factorization_gcd hn (pow_ne_zero _ (lcmUpto_ne_zero _)), factorization_pow]
  change N.factorization p - min (N.factorization p)
    (2 * (lcmUpto (M/2)).factorization p) = _
  rw [factorization_lcmUpto _ hp]
  split
  next h =>
    rw [Nat.log_eq_zero_iff.mpr (Or.inl (show M/2 < p by omega))]
    simp
  next h =>
    have hlog := Nat.log_pos hp.one_lt (show p ≤ M/2 by omega)
    have hdiv := Nat.log_mono_right (b := p) (Nat.div_le_div_left hp.two_le (by decide : 0 < 2) :
      M / p ≤ M / 2)
    rw [Nat.log_div_base] at hdiv
    omega

private theorem trace_dvd_at_prime {p : ℕ} (hp : p.Prime) :
    p ∣ thetaTrace (p+1) ↔ sexticPrimeCodeCount p = 0 := by
  by_cases h3 : p = 3
  · subst p
    rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  by_cases h23 : p = 23
  · subst p
    rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  exact (sextic_trace_residues hp h3 h23).1

/-- One integer, computed without factoring or listing the primes in the band. -/
noncomputable def exactTraceShell (M : ℕ) : ℕ := upperWindowPart M (sexticTraceGcd M)

theorem upperWindowPart_eq_prime_product (a : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hTest : ∀ p, p.Prime → (p ∣ a p ↔ P p)) (M : ℕ) :
    upperWindowPart M (clearedWindowGcd a M) =
      ∏ p ∈ (primesLE M).filter (fun p => M < 2*p ∧ P p), p := by
  let G := clearedWindowGcd a M
  let S := (primesLE M).filter (fun p => M < 2*p ∧ P p)
  have hg : 0 < G := clearedWindowGcd_pos _ _
  have hdiv : G ∣ lcmUpto M := clearedWindowGcd_dvd _ _
  have hpos : 0 < upperWindowPart M G :=
    Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hg)
  have hprime {p : ℕ} (hp : p ∈ S) : p.Prime :=
    prime_of_mem_primesLE (mem_filter.mp hp).1
  have hprod : 0 < ∏ p ∈ S, p := prod_pos fun _ h => (hprime h).pos
  apply eq_of_factorization_eq hpos.ne' hprod.ne'
  intro p
  by_cases hp : p.Prime
  · have hd := upperWindowPart_valuation hdiv hp
    change (upperWindowPart M G).factorization p = _ at hd
    change _ = (∏ q ∈ S, q).factorization p
    rw [hd, factorization_prod_apply (fun q h => (hprime h).ne_zero)]
    have hindicator : (∑ q ∈ S, q.factorization p) = if p ∈ S then 1 else 0 := by
      calc
        _ = ∑ q ∈ S, if q = p then 1 else 0 := by
          apply sum_congr rfl
          intro q hq
          by_cases he : q = p
          · subst q
            simp [hp.factorization_self]
          · rw [ite_eq_right he, factorization_eq_zero_of_not_dvd]
            exact fun h => he (((Nat.prime_dvd_prime_iff_eq hp (hprime hq)).mp h).symm)
        _ = _ := by simp
    rw [hindicator]
    by_cases hw : M < 2*p
    · rw [ite_eq_left hw]
      by_cases hpm : p ≤ M
      · have hmember : p ∈ S ↔ P p := by
          simp [S,mem_primesLE,hpm,hp,hw]
        have htest : p ∣ G ↔ P p :=
          (clearedWindowGcd_prime_iff _ hp hpm hw).trans (hTest p hp)
        by_cases hdvd : p ∣ G
        · rw [ite_eq_left (hmember.mpr (htest.mp hdvd))]
          have hl := (hp.pow_dvd_iff_le_factorization hg.ne' (k := 1)).mp (by simpa using hdvd)
          have hh : ¬2 ≤ G.factorization p := fun h =>
            clearedWindowGcd_square_free_at _ hp hpm hw ((hp.pow_dvd_iff_le_factorization hg.ne').mpr h)
          omega
        · rw [ite_eq_right (fun h => hdvd (htest.mpr (hmember.mp h)))]
          exact factorization_eq_zero_of_not_dvd hdvd
      · have hval := ((factorization_le_iff_dvd hg.ne' (lcmUpto_ne_zero M)).mpr hdiv) p
        rw [factorization_lcmUpto _ hp, Nat.log_eq_zero_iff.mpr (Or.inl (by omega))] at hval
        have hmissing : p ∉ S := fun h => hpm (le_of_mem_primesLE (mem_filter.mp h).1)
        rw [ite_eq_right hmissing]
        omega
    · have hmissing : p ∉ S := fun h => hw (mem_filter.mp h).2.1
      rw [ite_eq_right hw, ite_eq_right hmissing]
  · simp only [factorization_eq_zero_of_not_prime _ hp]

theorem exactTraceShell_eq_product (M : ℕ) :
    exactTraceShell M = ∏ p ∈ threeCycleBand M, p :=
  upperWindowPart_eq_prime_product _ _ (fun _ hp => trace_dvd_at_prime hp) M

private def splitTraceNumerator (n : ℕ) : ℕ :=
  if n = 3 ∨ n = 23 then 1 else thetaTrace (n+1) + 9*(n-1)

/-- The shifted trace tests the residue 9 at prime indices. At 3 and 23
the two generic trace tests degenerate; neither prime splits completely. -/
noncomputable def exactSplitShell (M : ℕ) : ℕ :=
  upperWindowPart M (clearedWindowGcd splitTraceNumerator M)

theorem exactSplitShell_eq_product (M : ℕ) :
    exactSplitShell M =
      ∏ p ∈ (primesLE M).filter (fun p => M < 2*p ∧ sexticPrimeCodeCount p = 3), p := by
  apply upperWindowPart_eq_prime_product
  intro p hp
  by_cases h : p = 3 ∨ p = 23
  · rcases h with rfl | rfl <;>
      rw [splitTraceNumerator, sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype] <;>
      decide +kernel
  · have hcast : ((splitTraceNumerator p : ℕ) : ZMod p) = (thetaTrace (p+1) : ZMod p) - 9 := by
      rw [splitTraceNumerator, ite_eq_right h, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le,
        ZMod.natCast_self, Nat.cast_one]
      push_cast
      ring
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, hcast, sub_eq_zero]
    exact (sextic_trace_residues hp (fun he => h (Or.inl he)) (fun he => h (Or.inr he))).2

open private prefix_partition threeCyclePrimes from SexticTraceAverage

/-- The logarithm of the corrected shell is the exact prefix increment. -/
theorem exactTraceShell_log (M : ℕ) :
    Real.log (exactTraceShell M) = threeCyclePrefix M - threeCyclePrefix (M/2) := by
  rw [exactTraceShell_eq_product, Nat.cast_prod, Real.log_prod, prefix_partition M]
  · ring
  · intro p hp
    exact_mod_cast (prime_of_mem_primesLE (mem_filter.mp hp).1).ne_zero

/-- Repeated halving now sums exact shells, down to the empty prefix. -/
noncomputable def exactTracePrefix (M : ℕ) : ℝ :=
  if _h : M = 0 then 0 else Real.log (exactTraceShell M) + exactTracePrefix (M/2)
termination_by M
decreasing_by omega

theorem exactTracePrefix_eq (M : ℕ) : exactTracePrefix M = threeCyclePrefix M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rw [exactTracePrefix]
    split
    next hz =>
      subst M
      simp [threeCyclePrefix,threeCyclePrimes]
    next hz =>
      rw [ih (M/2) (by omega), exactTraceShell_log]
      ring

/-- The original two-cutoff weights recover the actual three-cycle mass exactly. -/
theorem exactTraceAverage_eq {x : ℝ} (hx : 0 ≤ x) :
    tracePrefixAverage exactTracePrefix x = classBasePrimeMass x - classCompleteSplitMass x := by
  rw [funext exactTracePrefix_eq, threeCyclePrefix_average hx]

#print axioms upperWindowPart_valuation
#print axioms upperWindowPart_eq_prime_product
#print axioms exactTraceShell_eq_product
#print axioms exactSplitShell_eq_product
#print axioms exactTraceShell_log
#print axioms exactTracePrefix_eq
#print axioms exactTraceAverage_eq

end SuperZetaResearch.LiuComparison
