import ArcBands

/-! ## A direct statement for sums on [y,qy], with no scale terminology -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open MeasureTheory Points

def primeInterval (q : ℕ) (y : ℝ) (g : Gal(K/ℚ)) :=
  ∑ p ∈ (((Finset.range (⌊q*y⌋₊ + 1)).subtype Nat.Prime).filter
    (fun p => y ≤ (p.val:ℝ))), ordinary g p

lemma primeInterval_eq {q : ℕ} (h : 1 < (q:ℝ)) (t : ℝ) (g : Gal(K/ℚ)) :
    primeInterval q (exp t) g = (Band.single zero_lt_one h).weight (exp (-t)) (ordinary g) := by
  unfold primeInterval Band.weight
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  have hp : p ∈ (Finset.range (⌊q*exp t⌋₊ + 1)).subtype Nat.Prime ↔
      (p.val:ℝ) ≤ q*exp t :=
    Finset.mem_subtype.trans (Finset.mem_range.trans
      (Nat.lt_succ_iff.trans (Nat.le_floor_iff (by positivity))))
  rw [Finset.mem_filter,hp]
  refine Iff.trans ?_ ((Band.single zero_lt_one h).mem_primes (s := exp (-t)) (p := p)).symm
  rw [Band.carrier_single,Set.mem_Icc,
    exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _),one_mul,and_comm]

variable [IsGalois ℚ K]

theorem intervals (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (N : ℕ) (A W : ℝ), 0 < A ∧ 0 < W ∧ ∀ᶠ Y : ℝ in atTop,
      volume {t ∈ Set.Icc (log Y) (2*log Y) | ∃ g : Gal(K/ℚ),
        log Q.q / Module.finrank ℚ K + A*(log Y)^N/√Y ≤
          primeInterval Q.q (exp t) g} ≤ ENNReal.ofReal W := by
  obtain ⟨D,A,W,hd,ha,hw,h⟩ := bands Q hq
  have hq' : 1 < (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt
  let L := Band.single zero_lt_one hq'
  have fund : L.Fundamental Q.q := Band.fundamental_single _ _ hq' (by simp)
  refine ⟨D*51+1,A,W,ha,hw,?_⟩
  filter_upwards [tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (eventually_ge_atTop (Q.q:ℝ)),
    eventually_gt_atTop 0] with Y hy hY hy0
  have ht := hq'.le.trans hY
  have hpow := le_self_pow₀ ht hd.ne'
  have hc : L.carrier ⊆ Set.Icc (1/(log Y)^D) ((log Y)^D) := by
    unfold L
    rw [Band.carrier_single]
    exact Set.Icc_subset_Icc (by simpa using one_div_le_one_div_of_le zero_lt_one (ht.trans hpow)) (hY.trans hpow)
  have hn : (L.card:ℝ) ≤ exp (30*log Y) := by
    simp only [L,Band.card_single,Nat.cast_one]
    exact one_le_exp (by linarith)
  have hb := hy L fund hc hn
  have eq : exp (log Y / 2) = √Y := by
    rw [← log_sqrt hy0.le,exp_log (sqrt_pos.mpr hy0)]
  rw [eq] at hb
  simpa only [excessSet,primeInterval_eq hq',L] using hb

#print axioms primeInterval_eq
#print axioms intervals
end OrbArithmetic.Varying
