import OrbVariablePeak
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Perturb

/-! ## Allow a separate shift in every sensor

Adapts OpenAI math Activation/Gain/Global, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Simultaneous
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak ε : ℝ} {goal : T.I → ℝ} {d u : T.I → ℝ}

/-- A design of knobs and directions, with a common finite set of places. -/
structure Panel (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak : ℝ) (goal : T.I → ℝ) (ε : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  owner : Knob → T.I
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  above {θ} (h : θ ∈ region) (j s) (hs : 0 < (tent θ j).W s) :
    (tent θ j).W s ≤ (T.tent j).W s + ε
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : T.I → ℝ} (hr : ∀ j, 0 ≤ r j) (hshift : ∀ i, φ i = θ i - r (owner i)) (j s) :
    ((tent θ j).lower (r j)).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal (owner i) ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)

attribute [local instance] Panel.fin

/-- Build a design with a finite place set by taking the union over knobs. -/
lemma panel [Nonempty T.I] (he : 0 < ε) (hp : 0 < peak) (hg : ∀ j, 0 < goal j)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (goal j)) :
    Nonempty (Panel S T V d peak goal ε) := by
  classical
  -- Choose the uniform radii and margins, then bend.
  choose ρ hρ hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (lt_min (half_pos (hδ j)) he) (window j)).some
  let Knob := Σ j, (P j).I
  -- Query the gains at every knob center.
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  have totals (i : Knob) : goal i.1 ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    have h := hg i.1
    contrapose! h
    simpa [h] using totals i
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
    cover := ?_
  }⟩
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

#print axioms panel
end OrbArithmetic.Simultaneous
