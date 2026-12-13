import TraceMarks
import SharpAssembly

namespace CylinderBand.Twelve
open PrimeHorn FieldTarget FieldTarget.MinimalCompositum FieldTarget.PrimePairs
open FieldTarget.PrimePairs.ClassReadout Filter Real Finset DyadicPrimeWindow
open scoped Classical
noncomputable section

def sampledMark (P : PlaceChoices) (j : Fin 4) (p : ℕ) : ℝ :=
  if p ≠ 23 ∧ unit12 p then rawChannelMark P (j,2) p else 0

theorem sampled_sharp (P : PlaceChoices) (j : Fin 4) : SharpScore (sampledMark P j) := by
  intro ε hε hε'
  obtain ⟨A,hA,N,ha⟩ := SharpAssembly.sharp (TraceLower j) (TraceUpper j) ε hε hε'
  obtain ⟨B,hB,M,hb⟩ := SharpAssembly.sharp ↥quadraticInLower ↥sexticInUpper ε hε hε'
  obtain ⟨R,hR⟩ := eventually_atTop.mp (trace_raw_identity P j)
  have hd := traceDegree_pos j
  refine ⟨(traceDegree j)⁻¹ * A + (1/2)*B, by positivity, max (max N M) (2*R+46), fun m hm => ?_⟩
  have he : signAxis j * score (sampledMark P j) m =
      (traceDegree j)⁻¹ * score (weight (TraceLower j) (TraceUpper j)) m -
        (1/2)*score (weight ↥quadraticInLower ↥sexticInUpper) m := by
    unfold score
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hc,hp⟩ := mem_filter.mp hp
    have hlow : m < 2*p := (mem_filter.mp hc).2
    have h₂ : ¬ 2 ∣ p := fun h => (show p ≠ 2 by omega)
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h).symm
    have h₃ : ¬ 3 ∣ p := fun h => (show p ≠ 3 by omega)
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).symm
    have hu : unit12 p := by unfold unit12; omega
    rw [sampledMark, ite_eq_left (And.intro (show p ≠ 23 by omega) hu)]
    exact hR p (by omega) hp hu
  have hs : |signAxis j| = 1 := by unfold signAxis; split <;> norm_num
  have hrewrite : |signAxis j * score (sampledMark P j) m| = |score (sampledMark P j) m| := by
    rw [abs_mul, hs, one_mul]
  rw [← hrewrite, he, add_mul, mul_assoc, mul_assoc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (traceDegree j)⁻¹),
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha m (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_left (hb m (by omega)) (by positivity))

def inclusiveSum (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ (range (m+1)).filter Nat.Prime, v p

theorem inclusive_step (v : ℕ → ℝ) (m : ℕ) :
    inclusiveSum v m = score v m + inclusiveSum v (m/2) := by
  let S := fun n : ℕ => (range (n+1)).filter Nat.Prime
  have hsub : S (m/2) ⊆ S m := by
    intro p hp
    simp only [S, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have he : FieldTarget.PrimePairs.shell m = S m \ S (m/2) := by
    ext p
    by_cases hp : p.Prime <;>
      simp [FieldTarget.PrimePairs.shell, S, cellIndices, hp]
    omega
  rw [score, he, sum_sdiff_eq_sub hsub, ← sub_eq_iff_eq_add]
  rfl

theorem sharp_inclusive {v : ℕ → ℝ} (hv : SharpScore v) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ K ≥ 0, ∀ m : ℕ, |inclusiveSum v m| ≤ K*(m:ℝ)^(1/2+ε) := by
  let α := 1/2+ε
  have hα : 0 < α := by unfold α; positivity
  let r := (1/2:ℝ)^α
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  obtain ⟨A,hA,N,ha⟩ := hv ε hε hε'
  let D := ∑ n ∈ range N, |inclusiveSum v n|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  let K := A/(1-r) + D
  have hd : 0 < 1-r := sub_pos.mpr hr
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hratio : A + K*r ≤ K := by
    have h : A/(1-r) ≤ K := le_add_of_nonneg_right hD
    linarith [(div_le_iff₀ hd).mp h]
  refine ⟨K,hK,fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    change |inclusiveSum v m| ≤ K*(m:ℝ)^α
    by_cases hm : m = 0
    · have hz : inclusiveSum v 0 = 0 := by
        rw [inclusiveSum, sum_filter]
        simp [Nat.not_prime_zero]
      rw [hm, hz, abs_zero]
      exact mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hn : m < N
    · have hle : |inclusiveSum v m| ≤ D :=
        single_le_sum (f := fun n => |inclusiveSum v n|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have hk : D ≤ K := le_add_of_nonneg_left (by positivity)
      exact hle.trans (hk.trans (le_mul_of_one_le_right hK (Real.one_le_rpow
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) hα.le)))
    have hhalf : ((m/2:ℕ):ℝ) ≤ 1/2*(m:ℝ) := by
      have h : 2*((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
      linarith
    have hp := Real.rpow_le_rpow (by positivity) hhalf hα.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
    rw [inclusive_step]
    refine (abs_add_le _ _).trans ((add_le_add (ha m (by omega))
      ((ih (m/2) (by omega)).trans (mul_le_mul_of_nonneg_left hp hK))).trans ?_)
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)

theorem sampled_cut_bound (P : PlaceChoices) (j : Fin 4) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ K ≥ 0, ∀ {T y : ℝ}, 1 ≤ y → y ≤ 2*T → ∀ s : Bool,
      |∑ p ∈ Order.cut (sample (cutoff T)) s y, rawChannelMark P (j,2) p| ≤ K*exp ((1/2+ε)*y) := by
  obtain ⟨K,hK,hpre⟩ := sharp_inclusive (sampled_sharp P j) hε hε'
  refine ⟨K,hK,fun {T y} hy hyT s => ?_⟩
  let X := strictCutArgument s y
  let m := ⌈X⌉₊ - 1
  obtain ⟨hlo,hhi⟩ := strictCutArgument_bounds s y
  have hX : 0 < X := (exp_pos _).trans_le hlo
  have hm : m+1 = ⌈X⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hX)
  have hm' : (m:ℝ) ≤ exp y := by
    have h : (m:ℝ) + 1 = (⌈X⌉₊:ℝ) := by exact_mod_cast hm
    have hlt := Nat.ceil_lt_add_one hX.le
    cases s
    · simp only [X, strictCutArgument, Bool.false_eq_true, ite_false] at hlt h
      linarith
    · have hc : ⌈X⌉₊ = ⌊exp y⌋₊+1 := by
        change ⌈(⌊exp y⌋₊:ℝ)+1⌉₊ = _
        rw [← Nat.cast_one, ← Nat.cast_add, Nat.ceil_natCast]
      rw [show m = ⌊exp y⌋₊ by omega]
      exact Nat.floor_le (exp_nonneg y)
  let Q := Order.cut (sample (cutoff T)) s y
  let R := (range (m+1)).filter Nat.Prime
  have he : Q = R.filter (fun p => p ≠ 23 ∧ unit12 p) := by
    ext p
    simp only [Q, Order.cut, sample, R, mem_filter, mem_Icc, mem_range, hm, Nat.lt_ceil]
    by_cases hp : p.Prime
    · rw [show (p:ℝ) < X ↔ _ from strictCutArgument_lt_iff s y hp]
      have hcut : (if s then log (p:ℝ) ≤ y else log (p:ℝ) < y) → p ≤ cutoff T := by
        intro h
        have hl : log (p:ℝ) ≤ y := by split at h <;> linarith
        exact Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mp (hl.trans hyT))
      have hp1 : 1 ≤ p := hp.pos
      tauto
    · simp [hp]
  change |∑ p ∈ Q, _| ≤ _
  rw [he, sum_filter]
  refine (hpre m).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine (Real.rpow_le_rpow (by positivity) hm' (by positivity : 0 ≤ 1/2+ε)).trans_eq ?_
  rw [Real.rpow_def_of_pos (exp_pos _), log_exp, mul_comm]

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.sampled_sharp
#print axioms CylinderBand.Twelve.inclusive_step
#print axioms CylinderBand.Twelve.sharp_inclusive
#print axioms CylinderBand.Twelve.sampled_cut_bound
