import WidthMesh

/-! ## Purchase with a fixed additive fee at any requested slope -/
/-! ## A receiver with a price for the width left uncovered -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

omit [NumberField K] [IsAlgClosed A] in
theorem mesh_patch [Finite L] [Nonempty L] [Mask.Law]
    (V : View Plane L) (P : Pricing (𝓞 K) A)
    (j : ℕ) (old : Backs T z B 0) {u D : ℝ} (hu : 0 < u)
    (below : ∀ x ∈ B.carrier, x < u) (hD : 0 < D) :
    ∃ (W : Sensors (𝓞 K) L) (C : Band), Preserves T W ∧ Stored W z C j ∧
      (∀ x ∈ C.carrier, x < u) ∧ C.logLength = D + B.logLength ∧
      W.bar V P ≤ T.bar V P + (tilt j * D + 1) * n := by
  let r := exp (-D)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hD)
  obtain ⟨b,hb,hbB,hbu⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    ((tiny_below B).and ((eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨C,hcarr,len⟩ := append_below B (mul_pos hr hb) (mul_lt_of_lt_one_left hb hr') hbB
  obtain ⟨m,e,c,he,hc,ends,bill⟩ := mesh j hD
  have finish : b ≤ (r*b)*c^m := by
    have one : r*b*exp D = b := by
      unfold r
      rw [mul_right_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]
    exact one.ge.trans (mul_le_mul_of_nonneg_left ends (mul_pos hr hb).le)
  obtain ⟨W,keep,_,cover,fee⟩ := spread T V P z j he hc (mul_pos hr hb) m
  refine ⟨W,C,keep,?_,?_,?_,?_⟩
  · obtain ⟨η,hη,back⟩ := old
    refine ⟨min η (log c),lt_min hη (log_pos hc),?_⟩
    intro x hx l
    rw [hcarr] at hx
    rcases hx with hx|hx
    · obtain ⟨t,ht,works⟩ := cover x ⟨hx.1,hx.2.trans finish⟩ l
      exact ⟨_,ht,fun y hy near => works y hy (le_min_iff.mp near).2⟩
    · obtain ⟨t,ht,hold⟩ := back x hx l
      have small : tilt j ≤ slope 0 := by
        apply le_trans (tilt_high j)
        norm_num [Windows.slope,decay]
      exact ⟨_,keep ht,fun y hy near =>
        (mul_le_mul_of_nonneg_right small hy.le).trans (hold y hy (le_min_iff.mp near).1)⟩
  · intro x hx
    rw [hcarr] at hx
    exact hx.elim (fun hx => hx.2.trans_lt hbu) (below x)
  · rw [len,log_mul hr.ne' hb.ne']
    unfold r
    rw [log_exp]
    ring
  · refine fee.trans (add_le_add le_rfl ?_)
    rw [mul_comm (tilt j*D+1)]
    exact mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg _)

#print axioms mesh_patch
end OrbArithmetic.Width
