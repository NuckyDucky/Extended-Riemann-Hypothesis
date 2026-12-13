import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the exact mass of a scaled prime interval

The input matches the first-moment limit and segment convention of
OpenAI math, Primes/ChebotarevProof.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

For a fixed additive mesh, compare both endpoints of every cell with the
logarithmic increment. The local error is quadratic in the cell width.
The total error can therefore be made arbitrarily small on any compact
interval of positive scales.
-/

namespace FieldTarget.OrbitDensity

open Filter Real Finset
open scoped Topology

variable {S : ℝ → ℝ → Finset Nat.Primes} {w : Nat.Primes → ℝ}

private theorem mesh_error {a u v ε : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (huv : u < v) (hε : 0 < ε) (hwidth : v - u ≤ ε * (a * a) / 2) :
    log v - log u - ε * (v - u) < (v - u) / v ∧
    (v - u) / u < log v - log u + ε * (v - u) := by
  have hu := ha.trans_le hau
  have hv := hu.trans huv
  have upper : log v - log u ≤ (v - u) / u := by
    rw [← log_div hv.ne' hu.ne', sub_div, div_self hu.ne']
    exact log_le_sub_one_of_pos (div_pos hv hu)
  have lower : log u - log v ≤ (u - v) / v := by
    rw [← log_div hu.ne' hv.ne', sub_div, div_self hv.ne']
    exact log_le_sub_one_of_pos (div_pos hu hv)
  have low : (v - u) / v ≤ log v - log u := by
    rw [show v - u = -(u - v) by ring, neg_div]
    linarith only [lower]
  have small : (v - u) / (u * v) < ε := by
    apply (div_lt_iff₀ (mul_pos hu hv)).mpr
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hau (hau.trans huv.le) ha.le hu.le) hε.le
    linarith only [hwidth, h, mul_pos hε (mul_pos ha ha)]
  have gap : (v - u) / u - (v - u) / v < ε * (v - u) := calc
    _ = (v - u) / (u * v) * (v - u) := by field_simp
    _ < _ := mul_lt_mul_of_pos_right small (sub_pos.mpr huv)
  constructor <;> linarith only [upper, low, gap]

/-- A first-moment limit at every positive endpoint gives the logarithmic
mass of the half-open interval (a,b]. -/
theorem interval
    (mem : ∀ {s z : ℝ} {p : Nat.Primes}, 0 < s → (p ∈ S s z ↔ s * p.val ≤ z))
    (nn : ∀ p, 0 ≤ w p)
    (lim : ∀ {z : ℝ}, 0 < z →
      Tendsto (fun s => ∑ p ∈ S s z, s * p.val * w p) (𝓝[>] 0) (𝓝 z))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun s => ∑ p ∈ S s b \ S s a, w p) (𝓝[>] 0) (𝓝 (log b - log a)) := by
  have mono {s u v : ℝ} (hs : 0 < s) (huv : u ≤ v) : S s u ⊆ S s v :=
    fun _ hp => (mem hs).mpr (((mem hs).mp hp).trans huv)
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let ε := e / (b - a)
  have hε : 0 < ε := div_pos he (sub_pos.mpr hab)
  let d := ε * (a * a) / 2
  have hd : 0 < d := by unfold d; positivity
  let F (s z : ℝ) := ∑ p ∈ S s z, w p
  let good (u v : ℝ) := ∀ᶠ s in 𝓝[>] (0 : ℝ),
    |(F s v - F s u) - (log v - log u)| < ε * (v - u)
  have cell (u v : ℝ) (hau : a ≤ u) (huv : u < v) (hwidth : v - u ≤ d) : good u v := by
    have hu := ha.trans_le hau
    have hv := hu.trans huv
    obtain ⟨l,r⟩ := mesh_error ha hau huv hε hwidth
    have h := (lim hv).sub (lim hu)
    unfold good
    filter_upwards [self_mem_nhdsWithin,
      h.eventually (lt_mem_nhds ((lt_div_iff₀' hv).mp l)),
      h.eventually (gt_mem_nhds ((div_lt_iff₀' hu).mp r))] with s hs hl hr
    have hs' : 0 < s := hs
    have sub := mono hs' huv.le
    let M := ∑ p ∈ S s v \ S s u, s * p.val * w p
    have bounds : u * (F s v - F s u) ≤ M ∧ M ≤ v * (F s v - F s u) := by
      unfold F M
      rw [← sum_sdiff_eq_sub sub, mul_sum, mul_sum]
      constructor
      · apply sum_le_sum
        intro p hp
        have hp' := (mem_sdiff.mp hp).2
        exact mul_le_mul_of_nonneg_right (lt_of_not_ge (fun h => hp' ((mem hs').mpr h))).le (nn p)
      · exact sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_right ((mem hs').mp (mem_sdiff.mp hp).1) (nn p)
    rw [← sum_sdiff_eq_sub sub] at hl hr
    have lo := (mul_lt_mul_iff_right₀ hv).mp (hl.trans_le bounds.2)
    have hi := (mul_lt_mul_iff_right₀ hu).mp (bounds.1.trans_lt hr)
    rw [abs_lt]
    constructor <;> linarith only [lo, hi]
  have steps (n : ℕ) (v : ℝ) (hav : a < v) (hn : v - a < n * d) : good a v := by
    induction n generalizing v with
    | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
    | succ n ih =>
      rcases le_or_gt (v - a) d with h | h
      · exact cell a v le_rfl hav h
      have hcut : a < v - d := by linarith
      push_cast at hn
      have first := ih (v - d) hcut (by linarith)
      have last := cell (v - d) v hcut.le (by linarith) (by linarith)
      unfold good at *
      filter_upwards [first, last] with s h₁ h₂
      rw [abs_lt] at h₁ h₂ ⊢
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / d)
  have final := steps n b hab ((div_lt_iff₀ hd).mp hn)
  unfold good F at final
  filter_upwards [self_mem_nhdsWithin, final] with s hs h
  rw [Real.dist_eq, sum_sdiff_eq_sub (mono hs hab.le)]
  rwa [show ε * (b - a) = e from div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at h

end FieldTarget.OrbitDensity

#print axioms FieldTarget.OrbitDensity.interval
