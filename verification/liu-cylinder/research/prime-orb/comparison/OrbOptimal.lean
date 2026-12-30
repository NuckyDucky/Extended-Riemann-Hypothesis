import OrbReserveShift

/-!
# Optimal use of the strip surplus

For fixed sensors the old charge contributes A and the new strip contributes
B at unit surplus. Compare all admissible surpluses by the exponential
tangent inequality. The comparison includes margins below one.
-/

noncomputable section
namespace PrimeOrb.Optimal

open Real

private theorem exists_root {x : ℝ} (hx : 0 ≤ x) :
    ∃ w : ℝ, 0 ≤ w ∧ w * exp w = x := by
  have hc : Continuous (fun w : ℝ => w * exp w) := continuous_id.mul Real.continuous_exp
  have hright : x ≤ x * exp x := by
    simpa using (mul_le_mul_of_nonneg_left (Real.one_le_exp hx) hx)
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hx hc.continuousOn
    (show x ∈ Set.Icc ((0 : ℝ) * exp 0) (x * exp x) from ⟨by simpa using hx, hright⟩)
  exact ⟨w, hw.1, he⟩

/-- The nonnegative inverse of w ↦ w exp w, extended by zero for x < 0. -/
def W (x : ℝ) : ℝ := Classical.choose (exists_root (le_max_left (0 : ℝ) x))

theorem W_spec {x : ℝ} (hx : 0 ≤ x) : 0 ≤ W x ∧ W x * exp (W x) = x := by
  have h := Classical.choose_spec (exists_root (le_max_left (0 : ℝ) x))
  exact ⟨h.1, h.2.trans (max_eq_right hx)⟩

theorem W_unique {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (he : w * exp w = x) :
    w = W x := by
  have mono : StrictMonoOn (fun t : ℝ => t * exp t) (Set.Ici 0) := by
    intro a ha b _ hab
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab.le) ha).trans_lt
      (mul_lt_mul_of_pos_right hab (Real.exp_pos b))
  exact mono.injOn hw (W_spec hx).1 (he.trans (W_spec hx).2.symm)

def cost (A B σ : ℝ) : ℝ := (A + B * exp (σ - 1)) / σ

/-- Spend the entire margin if there is no new charge. -/
def best (A B r : ℝ) : ℝ := if B = 0 then r else min r (1 + W (A / B))

variable {A B r s t : ℝ}

theorem admissible (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) :
    0 < best A B r ∧ best A B r ≤ r := by
  by_cases hz : B = 0
  · rw [best, ite_eq_left hz]
    exact ⟨hr, le_rfl⟩
  rw [best, ite_eq_right hz]
  exact ⟨lt_min hr (add_pos_of_pos_of_nonneg zero_lt_one
    (W_spec (div_nonneg hA hB)).1), min_le_left _ _⟩

/-- At the interior optimum the second factor vanishes. At a binding cap
both factors are nonnegative for every competitor. -/
private theorem slack (hA : 0 ≤ A) (hB : 0 < B) (htr : t ≤ r) :
    0 ≤ (best A B r - t) *
      (A - (best A B r - 1) * exp (best A B r - 1) * B) := by
  let w := W (A / B)
  have hw : 0 ≤ w ∧ w * exp w = A / B := W_spec (div_nonneg hA hB.le)
  have he : w * exp w * B = A := (eq_div_iff hB.ne').mp hw.2
  rw [best, ite_eq_right hB.ne']
  change 0 ≤ (min r (1 + w) - t) *
    (A - (min r (1 + w) - 1) * exp (min r (1 + w) - 1) * B)
  rcases le_total r (1 + w) with hc | hc
  · rw [min_eq_left hc]
    refine mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr ?_)
    have hs : r - 1 ≤ w := by linarith only [hc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hs (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le hw.1) hB.le).trans_eq he
  · rw [min_eq_right hc, add_sub_cancel_left, he, sub_self, mul_zero]

/-- The finite tangent comparison is strict at every distinct competitor. -/
theorem strict (hA : 0 ≤ A) (hB : 0 < B) (ht : 0 < t) (htr : t ≤ r)
    (hne : t ≠ best A B r) : cost A B (best A B r) < cost A B t := by
  have hs := (admissible hA hB.le (ht.trans_le htr)).1
  have tangent := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hne))
    (Real.exp_pos (best A B r - 1))
  rw [← Real.exp_add, show best A B r - 1 + (t - best A B r) = t - 1 by ring] at tangent
  rw [cost, cost, div_lt_div_iff₀ hs ht]
  linarith only [mul_lt_mul_of_pos_left tangent (mul_pos hs hB), slack hA hB htr]

theorem minimum (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (htr : t ≤ r) :
    cost A B (best A B r) ≤ cost A B t := by
  rcases hB.eq_or_lt with hz | hp
  · subst B
    simpa [cost, best] using (div_le_div_of_nonneg_left hA ht htr)
  by_cases he : t = best A B r
  · rw [he]
  exact (strict hA hp ht htr he).le

/-- With no old charge the unit choice is optimal whenever it fits. -/
theorem no_old (hB : 0 < B) (r : ℝ) : best 0 B r = min r 1 := by
  have h : (0 : ℝ) = W 0 := W_unique le_rfl le_rfl (zero_mul _)
  rw [best, ite_eq_right hB.ne', zero_div, ← h, add_zero]

/-- When the cap allows the stationary point, the optimized charge simplifies. -/
theorem interior (hA : 0 ≤ A) (hB : 0 < B) (fit : 1 + W (A / B) ≤ r) :
    cost A B (best A B r) = B * exp (W (A / B)) := by
  have hw := W_spec (div_nonneg hA hB.le)
  have he := (eq_div_iff hB.ne').mp hw.2
  rw [cost, best, ite_eq_right hB.ne', min_eq_right fit, add_sub_cancel_left,
    div_eq_iff (add_pos_of_pos_of_nonneg zero_lt_one hw.1).ne']
  linarith only [he]

/-- A direct test for improvement which requires no evaluation of W. -/
theorem two_iff (A B : ℝ) : cost A B 2 < cost A B 1 ↔ (exp 1 - 2) * B < A := by
  rw [cost, cost, show (2 : ℝ) - 1 = 1 by norm_num, sub_self, Real.exp_zero, div_one]
  constructor <;> intro h <;> linarith only [h]

open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
open Activation Activation.Gain PrimeOrb.Strips

set_option linter.concreteInstances false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

section
variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable [Sensors.Law] [Finite L] [Nonempty L] {F : Type} [Field F] [IsAlgClosed F]
    {H : ColdPrice F} {i : K →+* F} {U h R peak : ℝ} {u : T.I → ℝ}

/-- The optimal price bound and its comparison against every other feasible
surplus hold for the same sensors, strip and previous charge. -/
theorem strip_optimal (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (D : ℝ) {x : ℝ} (j : ℕ) (hx : 0 < x) (hp : 0 < peak)
    (hr : 0 < margin R x j)
    (hw : ∀ k l, WidthLE (T.z k l) h)
    (window : ∀ k, (T.tent k).Window (left D x j peak) (u k) peak)
    (gain : ∀ k, Gains S V (T.z k) (T.tent k) (left D x j peak) (u k)
      (h + margin R x j)) :
    let b := fee D x R * drop x j * (Fintype.card T.I : ℝ)
    let σ := best (peak * U) b (margin R x j)
    (S ++ T).bar V (H.global i) - S.bar V (H.global i) ≤ cost (peak * U) b σ ∧
      ∀ t : ℝ, 0 < t → t ≤ margin R x j → cost (peak * U) b σ ≤ cost (peak * U) b t := by
  intro b σ
  have ha := mul_nonneg hp.le hU
  have hb : 0 ≤ b := mul_nonneg (mul_pos (pos_fee D R hx) (pos_drop j hx)).le
    (Nat.cast_nonneg _)
  have hs := admissible ha hb hr
  refine ⟨?_, fun _ ht fit => minimum ha hb ht fit⟩
  have bound := ReserveShift.strip (T := T) (u := u) (R := R) (σ := σ)
    heat hPF old hU hh D j hx hp hs.1 hs.2 hw window gain
  rw [cost, le_div_iff₀ hs.1, mul_comm _ σ, mul_comm b]
  exact bound

end

#print axioms W_spec
#print axioms W_unique
#print axioms admissible
#print axioms strict
#print axioms minimum
#print axioms no_old
#print axioms interior
#print axioms two_iff
#print axioms strip_optimal
end PrimeOrb.Optimal
