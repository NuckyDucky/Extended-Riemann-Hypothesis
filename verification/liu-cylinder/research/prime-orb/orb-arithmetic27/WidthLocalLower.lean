import WidthTailFee

/-! ## A common shift with bonus support restricted to small centers

Adapts OpenAI math Activation/Gain/Global, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Localized
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Simultaneous

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak ε : ℝ} {d u : T.I → ℝ}
variable {cut R : ℝ}
attribute [local instance] Panel.fin

variable {Y : Sensors (𝓞 K) L}
variable [Sensors.Law] [Mask.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h t : ℝ}

theorem lower (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 0 ≤ R) (hcut : 0 < cut) (hp : 0 < peak) (ht : 0 ≤ t)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (hy : Supported Y T)
    (gain : ∀ j, Boost (S ++ Y) V (T.z j) (T.tent j) (d j) (u j) (h + 1) cut R) :
    (S ++ T).bar V (H.global i) -
      (S ++ T.lower (fun _ => t)).bar V (H.global i) ≤
      t * (U + 4 * (∑ j, Real.exp (-R)/d j) + ∑ _ : T.I, R/(cut/2)) := by
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_mono (T := T) (T' := T.lower (fun _ => t)) V (H.global i)
      (fun j => isEmptyElim j)
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero]
    exact le_trans (sub_nonpos.mpr hle) (mul_nonneg ht hU)
  let U' := U + 4 * (∑ j, Real.exp (-R)/d j) + ∑ _ : T.I, R/(cut/2)
  have lim : Tendsto (fun x : ℝ => (t+x)*U') (𝓝[>] 0) (𝓝 (t*U')) := by
    have hlim := (continuousWithinAt_id (s := Ioi (0:ℝ)) (x := 0)).const_add t
    simpa using (hlim.mul_const U').tendsto
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨f,bonus,total,loss⟩ := local_panel he hp (by linarith : 0 < h+1) hr hcut window gain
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
    · intro θ φ t hθ hφ ht hs
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ (r := fun _ => t) (fun _ => ht) hs j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ (r := fun _ => t) (fun _ => ht) hs j s).ge⟩)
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
  let M := ∑ v, w v
  let fee (k : f.Knob) := (h + bonus k)/M
  let high (_ : f.Knob) := (h + R)/M
  have gains : ∀ k, M * fee k + 1 ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [show M * fee k + 1 = h + 1 + bonus k by
      unfold fee;rw [mul_div_cancel₀ _ mass.ne'];ring]
    exact (total k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  unfold U'
  refine charge lower f.region_mem (by positivity) hz hb (w := w)
    rfl (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  have shift : ∀ᶠ c in 𝓝 (0:ℝ), θ - c • fee ∈ f.region := by
    have ct : ContinuousAt (fun c : ℝ => θ - c • fee) 0 := by fun_prop
    exact ct.eventually (by simpa)
  have high_mem : ∀ᶠ c in 𝓝 (0:ℝ), θ - c • high ∈ f.region := by
    have ct : ContinuousAt (fun c : ℝ => θ - c • high) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, shift.filter_mono nhdsWithin_le_nhds,
    high_mem.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with c step mem big (hc : 0 < c)
  let l (_ : T.I) := c / M * (h + R)
  have eq : B (θ - c • high) ≤ (S ++ (bent θ).lower l).bar V P := by
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_,((bent θ).lower l).has j,fun z => le_max_of_le_left ?_⟩
    refine (f.shift hθ' big (r := l) (fun _ =>
      mul_nonneg (div_pos hc mass).le (add_nonneg hh hr)) ?_ j z).ge
    intro k
    change θ k - c * ((h + R)/M) = θ k - (c / M) * (h + R)
    ring
  have small : 0 ≤ c/M := (div_pos hc mass).le
  have diff := charge_tail S T V P _ _ (mul_nonneg small hr) hcut
    (loss mem big _ small (fun k => by
      change θ k - c * ((h + bonus k)/M) - (θ k - c * ((h + R)/M)) = _
      ring))
  have pf := separate (T := bent θ) (D := f.D) (d := d) (R := fun _ => R)
    (B := fun v => B (θ - c • f.dir v)) hPF old hh (fun _ => hr) hw (f.cut hθ') rfl mass hc
    (fun δ hδ => eventually_all.mpr fun v =>
      thermal (H := H) (i := i) heat hy f hθ' (step v) v hc rfl δ hδ)
  have adjust : M * (∑ _ : T.I, c/M * R/(cut/2)) = c * (∑ _ : T.I, R/(cut/2)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ mass.ne',mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left diff mass.le).trans ?_
  rw [mul_add,adjust]
  have hold := (mul_le_mul_of_nonneg_left eq mass.le).trans pf
  exact (add_le_add hold le_rfl).trans_eq (by rw [mul_add c (U + _),add_assoc])

#print axioms lower
end OrbArithmetic.Localized
