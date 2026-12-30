import OrbActive

/-!
## An activation inequality with a different peak for each sensor

Pay for the common vertical shift up to the smallest remaining peak.
Remove one exhausted sensor and proceed on the smaller set. Equal
peaks are harmless because the method admits shifts of length zero.
-/
noncomputable section
namespace OrbArithmetic.Level
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal ε : ℝ} {d u : T.I → ℝ}

variable [Sensors.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h r x y : ℝ} {p : T.I → ℝ}

open scoped Classical

omit [Sensors.Law] in
/-- Scalar bookkeeping, independent of the definition of price. -/
lemma telescope {I : Type} (f : ℝ → ℝ) (p d : I → ℝ)
    {a c U Z : ℝ} (hu : 0 ≤ U) (top : ∀ i, p i ≤ Z)
    (exhausted : ∀ x, 0 ≤ x → (∀ i, p i ≤ x) → f x ≤ a)
    (step : ∀ (F : Finset I) (x y : ℝ), 0 ≤ x → x ≤ y → (∀ i ∉ F, p i ≤ x) →
      f x - f y ≤ (y-x) * (U + c * ∑ i ∈ F, 1/d i))
    (D : Finset I) (x : ℝ) (hx : 0 ≤ x) (ht : x ≤ Z)
    (live : ∀ i ∈ D, x ≤ p i) (gone : ∀ i ∉ D, p i ≤ x) :
    f x ≤ a + (Z-x)*U + c * ∑ i ∈ D, (p i - x)/d i := by
  induction D using Finset.strongInductionOn generalizing x with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|ne
    · simp only [Finset.sum_empty,mul_zero,add_zero]
      exact (exhausted x hx (fun i => gone i (by simp))).trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) hu))
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image D p ne
    have mov := step D x (p j) hx (live j hj) gone
    have rem := ih (D.erase j) (Finset.erase_ssubset hj) (p j) (hx.trans (live j hj))
      (top j) (fun i hi => hmin i (Finset.mem_of_mem_erase hi)) (by
        intro i hi
        by_cases h : i = j
        · exact (congrArg p h).le
        · exact (gone i (fun hh => hi (Finset.mem_erase.mpr ⟨h,hh⟩))).trans (live j hj))
    have sum : ∑ i ∈ D, (p i-x)/d i = (p j-x)*(∑ i ∈ D, 1/d i) +
        ∑ i ∈ D.erase j, (p i-p j)/d i := by
      rw [Finset.sum_erase_eq_sub (h := hj),sub_self,zero_div,sub_zero,
        Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [sum]
    linarith only [mov,rem]

theorem variable_peak (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ r) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) (p j))
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h+r))
    (top : ∀ j, p j ≤ peak)
    (pos : ∀ j, 0 ≤ p j) :
    (S ++ T).bar V (H.global i) ≤ S.bar V (H.global i) + peak*U +
      4*Real.exp (-(r-1)) * ∑ j, p j / d j := by
  have exhausted : ∀ x, 0 ≤ x → (∀ j, p j ≤ x) →
      level S T V H i x ≤ S.bar V (H.global i) := by
    intro x hx small
    exact S.bar_append_le (T := T.lower (fun _ => x)) V (H.global i) (fun j s => by
      change ((T.tent j).lower x).W s ≤ 0
      rw [Tent.W_lower,max_eq_left hx]
      exact sub_nonpos.mpr (((window j).bound s).le.trans (small j)))
  have z := telescope (level S T V H i) p d (c := 4*Real.exp (-(r-1))) hU top exhausted
    (fun D _ _ hx hy gone => active_price heat hPF old hU hh hr hp hw window gain top D hx hy gone)
    Finset.univ 0 le_rfl hp.le (fun j _ => pos j) (by simp)
  simpa only [level,Sensors.lower_zero,sub_zero] using z

#print axioms telescope
#print axioms variable_peak
end OrbArithmetic.Level
