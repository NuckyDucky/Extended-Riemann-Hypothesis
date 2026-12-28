import MultiPanel
import OrbStripLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Thermal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation

/-!
# Trading reserve against the coefficient of the price increment

This proof adapts OpenAI math, Activation/Gain/Global and Variation, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0, and the finite
perturbation and endpoint arguments of MultiPanel and OrbLowerPrice.

Keep the physical sensors fixed. Of the available gain h + r, pay h + R
in the product formula and use the remaining r - R in differentiation.
This gives one inequality for every vertical shift and every admissible
reserve. Neither the original activation inequality nor the unit-surplus
price theorem is used as a premise.
-/

noncomputable section
namespace PrimeOrb.ReserveShift

open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open OrbArithmetic.Simultaneous
open scoped Topology

set_option linter.concreteInstances false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

attribute [local instance] Panel.fin

section
variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable [Sensors.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h r R t peak : ℝ} {d u : T.I → ℝ}

/-- A partial lowering with any reserve between zero and the whole margin. -/
theorem shift (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 0 < r) (hR : 0 ≤ R) (fit : R ≤ r) (hp : 0 < peak) (ht : 0 ≤ t)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r - R) * ((S ++ T).bar V (H.global i) -
      (S ++ T.lower (fun _ => t)).bar V (H.global i)) ≤
      t * (U + 4 * Real.exp (-R) * ∑ j, 1 / d j) := by
  have hs := sub_nonneg.mpr fit
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_mono (T := T) (T' := T.lower (fun _ => t)) V (H.global i)
      (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hle)).trans (mul_nonneg ht hU)
  let U' := U + 4 * Real.exp (-R) * ∑ j, 1 / d j
  have lim : Tendsto (fun x : ℝ => (t+x)*U') (𝓝[>] 0) (𝓝 (t*U')) := by
    have hlim := (continuousWithinAt_id (s := Ioi (0:ℝ)) (x := 0)).const_add t
    simpa using (hlim.mul_const U').tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨f⟩ := panel (T := T) (d := d) (u := u) he hp (goal := fun _ => h + r)
    (fun _ => add_pos_of_nonneg_of_pos hh hr) window gain
  let bent (θ : f.Knob → ℝ) := { T with tent := f.tent θ }
  let P := H.global i
  let B θ := (S ++ bent θ).bar V P
  let C θ t := (S ++ (bent θ).lower (fun _ => t)).bar V P
  have lower : Lowering f.region B C := by
    constructor
    · intro θ hθ φ hφ hle
      exact S.bar_append_mono V P (fun j => .inr
        ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.mono hθ hφ hle j s)⟩)
    · exact fun _ _ => Sensors.Law.convex ..
    · intro θ φ t hθ hφ ht hstep
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ (r := fun _ => t) (fun _ => ht) hstep j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ (r := fun _ => t) (fun _ => ht) hstep j s).ge⟩)
  have hz : ∀ θ ∈ f.region, C θ (t+ε) ≤ (S ++ T.lower (fun _ => t)).bar V P := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_,(T.lower (fun _ => t)).has j,fun s => ?_⟩
    change ((f.tent θ j).lower (t+ε)).W s ≤ max (((T.tent j).lower t).W s) 0
    rw [Tent.W_lower,Tent.W_lower,max_eq_left ht,max_eq_left (by positivity : 0 ≤ t+ε)]
    rcases le_or_gt ((f.tent θ j).W s) 0 with hn|hn
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith only [f.above hθ j s hn])
  have hb : ∀ θ ∈ f.region, (S ++ T).bar V P ≤ B θ := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_, (bent θ).has j, fun s => ?_⟩
    rcases le_or_gt ((T.tent j).W s) 0 with hs | hs
    · exact le_max_of_le_right hs
    · exact le_max_of_le_left (f.anchor hθ j s hs)
  -- Gain estimate in place-sum notation.
  have : Nonempty f.D := f.nonempty.to_subtype
  let w (v : f.D) := v.val.place.weight
  have mass : 0 < ∑ v, w v :=
    Finset.sum_pos (fun v _ => v.val.place.weight_pos) Finset.univ_nonempty
  have gains : ∀ k, h + R + (r - R) ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [show h + R + (r - R) = h + r by ring]
    exact (f.gain k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  -- Differentiation uses r - R, while the finite-place comparison pays h + R.
  unfold U'
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  refine penalty_bound lower f.region_mem (by positivity) hz hb (add_nonneg hh hR)
    hs rfl mass (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with c step (hc : 0 < c)
  refine Sensors.Law.pf (T := bent θ) (D := f.D) (d := d) (B := fun v => B (θ - c • f.dir v))
    hPF old hh hR hw (f.cut hθ') rfl mass hc ?_
  exact fun ε hε => eventually_all.mpr fun v =>
    heat H i V S (bent θ) (f.tent (θ - c • f.dir v)) v hc (f.cover hθ' (step v) v c rfl) ε hε

/-- Unit surplus recovers the partial lowering used to price active sensors. -/
theorem unit_surplus (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ r) (hp : 0 < peak) (ht : 0 ≤ t)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (S ++ T).bar V (H.global i) - (S ++ T.lower (fun _ => t)).bar V (H.global i) ≤
      t * (U + 4 * Real.exp (-(r - 1)) * ∑ j, 1 / d j) := by
  have cost := shift (T := T) (d := d) (u := u) heat hPF old hU hh
    (zero_lt_one.trans_le hr) (sub_nonneg.mpr hr) (sub_le_self r zero_le_one)
    hp ht hw window gain
  rw [show r - (r - 1) = 1 by ring, one_mul] at cost
  exact cost

/-- At the peak the lowered sensors disappear. This is the full installation. -/
theorem activation (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 0 < r) (hR : 0 ≤ R) (fit : R ≤ r) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r - R) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-R) * ∑ j, 1 / d j) := by
  have gone : (S ++ T.lower (fun _ => peak)).bar V (H.global i) ≤ S.bar V (H.global i) := by
    apply S.bar_append_le
    intro j s
    change ((T.tent j).lower peak).W s ≤ 0
    rw [Tent.W_lower, max_eq_left hp.le]
    exact sub_nonpos.mpr ((window j).bound s).le
  have cost := shift (T := T) (d := d) (u := u) heat hPF old hU hh hr hR fit hp hp.le hw window gain
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left gone _) (sub_nonneg.mpr fit)).trans cost

open PrimeOrb.Strips

/-- A strip can spend any surplus σ. Its previous charge and the new charge
have different coefficients after division by σ. The choice σ = 1 gives
exactly the strip fee with no change to the previous charge. -/
theorem strip (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (D : ℝ) {x σ : ℝ} (j : ℕ) (hx : 0 < x) (hp : 0 < peak)
    (hs : 0 < σ) (fit : σ ≤ margin R x j)
    (hw : ∀ k l, WidthLE (T.z k l) h)
    (window : ∀ k, (T.tent k).Window (left D x j peak) (u k) peak)
    (gain : ∀ k, Gains S V (T.z k) (T.tent k) (left D x j peak) (u k)
      (h + margin R x j)) :
    σ * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * U + Real.exp (σ - 1) * (fee D x R * drop x j * (Fintype.card T.I : ℝ)) := by
  have cost := activation (T := T) (d := fun _ => left D x j peak) (u := u)
    heat hPF old hU hh (hs.trans_le fit) (sub_nonneg.mpr fit) (sub_le_self _ hs.le)
    hp hw window gain
  have scale : Real.exp (-(margin R x j - σ)) =
      Real.exp (σ - 1) * Real.exp (-(margin R x j - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show margin R x j - (margin R x j - σ) = σ by ring, scale,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at cost
  refine cost.trans_eq ?_
  rw [← strip_exact j hx hp]
  ring

end

/-- The symmetric reserve recovers the original class interface. -/
theorem half_law [Sensors.Law] (heat : Thermal) : Gain.Law := by
  constructor
  intro K A L _ _ _ _ _ _ H i hPF V S T U h r peak d u old hU hh hr hp hw window gain
  have cost := activation (T := T) (d := d) (u := u) heat hPF old hU hh hr
    (half_pos hr).le (half_le_self hr.le) hp hw window gain
  rw [show r - r / 2 = r / 2 by ring] at cost
  exact cost

#print axioms shift
#print axioms unit_surplus
#print axioms activation
#print axioms strip
#print axioms half_law
end PrimeOrb.ReserveShift
