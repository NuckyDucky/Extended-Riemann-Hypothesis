import AxisLayer
import OrbitFrobChebotarev

/-!
# Aggregate Frobenius density and auxiliary split primes

A unique unramified Frobenius accounts for each place, so the
aggregate weight is dLog away from the discriminant. The identity
series over the rationals supplies the band lower bound. The identity
series over the working field supplies the split prime.

Place summation and the split-window step adapt OpenAI math
Primes/FrobZeta.lean and Primes/ChebotarevProof.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0, and the
project's OrbitFrobChebotarev.lean.
-/
namespace FieldTarget.AxisLayer
open Filter Finset Real NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

section
variable [Fintype Gal(K/ℚ)]

theorem total :
    ∀ᶠ p : Nat.Primes in cofinite, ∑ g : Gal(K/ℚ), primeWeight g p = dLog p := by
  filter_upwards [eventually_unramified K] with p hp
  have hm : ∑ g : Gal(K/ℚ), mass g p = 1 := by
    rw [← sum_weight_pPlaces K p]
    simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass,frobPlaces,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨g,hg⟩ := exists_isFrob (hp v hv)
    rw [sum_eq_single g,ite_eq_left hg]
    · intro h _ hh
      exact ite_eq_right (fun he => hh (he.unique hg))
    · simp
  simp only [primeWeight,← sum_mul,hm,one_mul]

theorem total_band (B : Band) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∑ g : Gal(K/ℚ), B.weight x (primeWeight g) = B.weight x dLog := by
  let bad := {p : Nat.Primes | ∑ g : Gal(K/ℚ), primeWeight g p ≠ dLog p}
  have hf : bad.Finite := eventually_cofinite.mp (total K)
  have hzero : (0:ℝ) ∉ B.carrier := fun h => (B.pos_of_mem h).false
  have havoid (p : Nat.Primes) : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x * (p.val : ℝ) ∉ B.carrier := by
    have ht : Tendsto (fun x : ℝ => x * p.val) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x * p.val) (𝓝[>] 0) (𝓝 (0 * (p.val : ℝ))) from
        (show ContinuousAt (fun x : ℝ => x * p.val) 0 by fun_prop).continuousWithinAt.tendsto)
    exact ht.eventually (B.isCompact.isClosed.isOpen_compl.mem_nhds hzero)
  have hh : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ p ∈ bad, x * (p.val : ℝ) ∉ B.carrier :=
    (eventually_all_finite hf).mpr (fun p _ => havoid p)
  filter_upwards [hh] with x hx
  unfold Band.weight
  rw [sum_comm]
  exact sum_congr rfl fun p hp => of_not_not fun h => hx p h (B.mem_primes.mp hp)

theorem band (B : Band) {c : ℝ} (hc : c < B.logLength) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ ∑ g : Gal(K/ℚ), B.weight x (primeWeight g) := by
  obtain ⟨r,hr⟩ := identity ℚ
  have h := OrbitFrob.band_lower Module.finrank_pos hr B
    (show c < B.logLength / (Module.finrank ℚ ℚ : ℝ) by simpa using hc)
  filter_upwards [total_band K B,h] with x he hx
  rw [he]
  refine hx.trans (sum_le_sum fun p _ => ?_)
  exact mul_le_of_le_one_left (dLog_pos p).le (mass_le_one _ _)

end

open OrbitFrob (normalized segment mem_segment)

theorem split_window {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∃ p : Nat.Primes, x < log p.val ∧ log p.val ≤ x + η ∧ Splits K p := by
  obtain ⟨r,hr⟩ := identity K
  have lim := normalized Module.finrank_pos hr zero_lt_one (one_lt_exp_iff.mpr hη)
  rw [log_exp,log_one,sub_zero] at lim
  have ht : Tendsto (fun x => exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ => exp_pos _⟩
  filter_upwards [ht.eventually (lim.eventually (lt_mem_nhds hη))] with x hx
  obtain ⟨p,hp,hpw⟩ := exists_ne_zero_of_sum_ne_zero hx.ne'
  have hs := exp_pos (-x)
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have left := log_pos hp.2
  have right := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at left right
  rw [log_exp] at right
  refine ⟨p, by linarith, by linarith, ?_⟩
  by_contra hn
  exact (right_ne_zero_of_mul hpw) (by rw [primeWeight,mass_one,ite_eq_right hn,zero_mul])

theorem auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ log p.val ∧ log p.val ≤ 2 * m ^ 2 ∧ Splits K p := by
  have ht : Tendsto (fun m : ℝ => m ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  filter_upwards [ht.eventually (split_window K (η := log 2) (log_pos (by norm_num))),
    ht.eventually (eventually_ge_atTop (log 2))] with m hm hlarge
  obtain ⟨p,hl,hu,hsplit⟩ := hm
  exact ⟨p,hl.le,by linarith,hsplit⟩

end FieldTarget.AxisLayer

#print axioms FieldTarget.AxisLayer.total
#print axioms FieldTarget.AxisLayer.total_band
#print axioms FieldTarget.AxisLayer.band
#print axioms FieldTarget.AxisLayer.split_window
#print axioms FieldTarget.AxisLayer.auxPrime
