import Batteries.Tactic.OpenPrivate
import OrbitDensity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI

/-!
# Fixed-width split-prime windows and the band inequality

The first-moment input, segment convention, band disjointness argument
and identity Frobenius criterion come from OpenAI math,
Primes/ChebotarevProof.lean and Primes/FrobAPI.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
License in ../../external-comparison/original/lean/LICENSE.

We take the limit of the entire half-open partition before comparing
with the closed band. For the identity, any fixed positive logarithmic
width suffices.
-/

namespace FieldTarget.OrbitDensity

open Filter Finset Real NumberField
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private segment mem_segment densityOne DensityOne.nn DensityOne.limit from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof

variable {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}

private theorem normalized (hd : 0 < d) (hw : PrimeAnalytic w r d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun s => ∑ p ∈ segment s b \ segment s a, (d : ℝ) * w p)
      (𝓝[>] 0) (𝓝 (log b - log a)) := by
  have h := densityOne hd hw
  exact interval (S := segment) (fun hs => mem_segment hs)
    (DensityOne.nn h) (fun hz => DensityOne.limit h hz) ha hab

theorem band_lower (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let A (s : ℝ) (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have hlim : Tendsto (fun s => ∑ i ∈ B.intervals, ∑ p ∈ A s i, (d : ℝ) * w p)
      (𝓝[>] 0) (𝓝 B.logLength) := by
    unfold Band.logLength
    exact tendsto_finsetSum B.intervals fun i hi =>
      normalized hd hw (B.pos i hi) (B.lt i hi)
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (lt_mem_nhds ((lt_div_iff₀' hd').mp hc))] with s hs h
  have hs' : 0 < s := hs
  have mem {i : ℝ × ℝ} {p : Nat.Primes} (hp : p ∈ A s i) :
      s * p.val ∈ Set.Ioc i.1 i.2 := by
    obtain ⟨hv, hu⟩ := mem_sdiff.mp hp
    exact ⟨lt_of_not_ge (fun h => hu ((mem_segment hs').mpr h)), (mem_segment hs').mp hv⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint (A s) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun p hpi hpj => ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  have sub : B.intervals.biUnion (A s) ⊆ B.primes s := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hpi)))
  apply (mul_le_mul_iff_right₀ hd').mp
  refine h.le.trans ?_
  rw [← sum_biUnion disj, Band.weight, mul_sum]
  exact sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg hd'.le (hw.nonneg p))

/-- Arbitrarily short fixed log-windows eventually contain split primes. -/
theorem split_window (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∃ p : Nat.Primes, x < log p.val ∧ log p.val ≤ x + η ∧ Splits K p := by
  obtain ⟨r, hr⟩ := h 1
  have lim := normalized Module.finrank_pos hr zero_lt_one (one_lt_exp_iff.mpr hη)
  rw [log_exp, log_one, sub_zero] at lim
  have ht : Tendsto (fun x => exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ => exp_pos _⟩
  filter_upwards [ht.eventually (lim.eventually (lt_mem_nhds hη))] with x hx
  obtain ⟨p, hp, hpw⟩ := exists_ne_zero_of_sum_ne_zero hx.ne'
  have hs := exp_pos (-x)
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have left := log_pos hp.2
  have right := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at left right
  rw [log_exp] at right
  refine ⟨p, by linarith, by linarith, ?_⟩
  by_contra hn
  exact (right_ne_zero_of_mul hpw) (by rw [primeWeight, mass_one, ite_eq_right hn, zero_mul])

theorem chebotarev (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact band_lower Module.finrank_pos hr B
  auxPrime := by
    have ht : Tendsto (fun m : ℝ => m ^ 2) atTop atTop :=
      tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
    filter_upwards [ht.eventually (split_window K h (η := log 2) (log_pos (by norm_num))),
      ht.eventually (eventually_ge_atTop (log 2))] with m hm hlarge
    obtain ⟨p, hl, hu, hsplit⟩ := hm
    exact ⟨p, hl.le, by linarith, hsplit⟩

end FieldTarget.OrbitDensity

#print axioms FieldTarget.OrbitDensity.band_lower
#print axioms FieldTarget.OrbitDensity.split_window
#print axioms FieldTarget.OrbitDensity.chebotarev
