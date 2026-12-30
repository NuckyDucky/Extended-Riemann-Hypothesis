import MultiLower

/-! ## A larger gain confined to small centers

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

def Boost {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal cut R : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ρ ≤ Real.log 2 ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal + (if s ≤ cut then R else 0) ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)

def LocalFee {h : ℝ} (f : Panel S T V d peak (fun _ => h) ε) (cut R : ℝ) : Prop :=
  ∃ bonus : f.Knob → ℝ,
    (∀ k, h + bonus k ≤ ∑ v ∈ f.D, v.place.weight * f.dir v k) ∧
    ∀ {θ φ}, θ ∈ f.region → φ ∈ f.region → ∀ r : ℝ, 0 ≤ r →
      (∀ k, θ k - φ k = r*(R-bonus k)) → ∀ (j : T.I) x,
        (f.tent θ j).W x ≤ max ((f.tent φ j).W x) 0 + (if cut/2 < x then r*R else 0)

lemma local_panel [Nonempty T.I] {h : ℝ} (he : 0 < ε) (hp : 0 < peak)
    (hg : 0 < h) (hr : 0 ≤ R) (_hc : 0 < cut)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Boost S V (T.z j) (T.tent j) (d j) (u j) h cut R) :
    ∃ f : Panel S T V d peak (fun _ => h) ε, LocalFee f cut R := by
  classical
  -- Choose the uniform radii and margins, then bend.
  choose ρ hρ near hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (lt_min (half_pos (hδ j)) he) (window j)).some
  let Knob := Σ j, (P j).I
  -- Query the gains at every knob center.
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  let bonus (i : Knob) : ℝ := if (P i.1).center i.2 ≤ cut then R else 0
  have htotal (i : Knob) : h + bonus i ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have totals (i : Knob) : h ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    exact le_trans (le_add_of_nonneg_right (by unfold bonus; split <;> linarith)) (htotal i)
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    have pos := hg
    contrapose! pos
    simpa [pos] using totals i
  -- Assemble the perturbed sensors.
  let slice (θ : Knob → ℝ) (j : T.I) := fun k => θ ⟨j, k⟩
  refine ⟨{
    Knob := Knob
    owner := Sigma.fst
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    region_mem := eventually_all.mpr fun j => by
      have hc : ContinuousAt (fun θ => slice θ j) 0 :=
        (continuous_pi (fun k => continuous_apply (⟨j, k⟩ : Knob))).continuousAt
      exact hc.eventually (P j).region_mem
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    above h j s hs := by
      obtain ⟨k,_,hs'⟩ := (P j).loss (h j) (h j) s
      exact (hs' hs).2.2.trans (add_le_add le_rfl (min_le_right ..))
    mono h h' hle j := (P j).mono (h j) (h' j) (fun _ => hle _)
    shift h h' _ hr hshift j := (P j).shift (h j) (h' j) (hr j) (fun k => hshift ⟨j,k⟩)
    D := D
    nonempty := hD
    dir := dir
    gain := totals
    cover := by
      -- A single place step is covered by the requested tags.
      intro θ φ h h' v c hstep j
      refine ⟨{k : (P j).I // v ∈ E ⟨j, k⟩}, inferInstance,
        fun a => n ⟨j, a.1⟩ v,
        fun a g => ∀ q : Plane, q 0 ∈ Icc (d j) (u j) →
          |Real.log (q 0) - Real.log ((P j).center a.1)| ≤ ρ j →
          (T.tent j).W (q 0) + δ j ≤ g q,
        _, half_pos (hδ j), fun a => cert _ v a.2, ?_⟩
      intro q hq
      obtain ⟨k, loss, hopen⟩ := (P j).loss (h j) (h' j) (q 0)
      have hj : slice θ j k - slice φ j k = c * dir v ⟨j, k⟩ := by
        simp [hstep, slice]
      rw [hj] at loss
      have hv : v ∈ E ⟨j, k⟩ := by
        by_contra hn
        simp only [dir, ite_eq_right hn, mul_zero, sub_nonpos] at loss
        exact hq.not_ge (loss.trans (le_max_right ..))
      simp only [dir, ite_eq_left hv] at loss
      refine ⟨⟨k, hv⟩, (sub_le_iff_le_add'.mp loss).trans (add_le_add_left (le_max_right ..) _), ?_⟩
      obtain ⟨hs, close, hb⟩ := hopen ((le_max_left ..).trans_lt hq)
      intro g hreq
      apply le_trans _ (hreq q hs close)
      linarith only [hb,min_le_left (δ j/2) ε]
  },bonus,htotal,?_⟩
  intro θ φ hθ hφ r hnr hs j x
  change ((P j).tent (slice θ j)).W x ≤ max (((P j).tent (slice φ j)).W x) 0 + _
  have pos : 0 ≤ (if cut/2 < x then r*R else 0) := by split <;> positivity
  by_cases hpos : 0 < ((P j).tent (slice θ j)).W x
  · obtain ⟨k,loss,close⟩ := (P j).loss (hθ j) (hφ j) x
    have eq : slice θ j k - slice φ j k = r*(R-bonus ⟨j,k⟩) := hs _
    rw [eq] at loss
    refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    apply (sub_le_iff_le_add').mp
    refine loss.trans ?_
    change r*(R-(if (P j).center k ≤ cut then R else 0)) ≤ _
    split_ifs with hs' hx hx
    · rw [sub_self,mul_zero]; positivity
    · rw [sub_self,mul_zero]
    · rw [sub_zero]
    · exfalso
      obtain ⟨inside,nearby,_⟩ := close hpos
      have hx' := (window j).pos.trans_le inside.1
      have hh := (window j).pos.trans_le ((P j).center_mem k).1
      have ht : (P j).center k ≤ 2*x := by
        rw [← Real.log_le_log_iff hh (by positivity),Real.log_mul (by norm_num) hx'.ne']
        linarith only [(abs_le.mp nearby).1,near j]
      linarith only [ht,hs',hx]
  · exact (not_lt.mp hpos).trans ((le_max_right ..).trans (le_add_of_nonneg_right pos))

#print axioms local_panel
end OrbArithmetic.Localized
