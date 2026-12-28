import WidthPurchase
import WidthExtend

/-! ## Add a prescribed length below any existing band -/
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
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

def empty : Band := ⟨∅,by simp,by simp,by simp⟩

@[simp] lemma empty_carrier : empty.carrier = ∅ := by simp [Band.carrier,empty]
@[simp] lemma empty_length : empty.logLength = 0 := by simp [Band.logLength,empty]

omit [NumberField K] in
lemma backs_empty (T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) :
    Backs T z empty 0 := ⟨1,one_pos,by simp⟩

def bill (j : ℕ) (D : ℝ) := tilt j * (D+j+log 32)

variable [Finite L] [Nonempty L] [Mask.Law] [NeZero n]

omit [NumberField K] [IsAlgClosed A] in
theorem patch (V : View Plane L) (P : Pricing (𝓞 K) A)
    (j : ℕ) (old : Backs T z B 0) {u D : ℝ} (hu : 0 < u)
    (below : ∀ x ∈ B.carrier, x < u) (hD : 0 < D) :
    ∃ (W : Sensors (𝓞 K) L) (C : Band), Preserves T W ∧ Stored W z C (j+1) ∧
      (∀ x ∈ C.carrier, x < u) ∧ C.logLength = D + B.logLength ∧
      W.bar V P ≤ T.bar V P + bill j D * n := by
  let r := exp (-D)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hD)
  obtain ⟨b,hb,hbB,hbu⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    ((tiny_below B).and ((eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨C,hc,len⟩ := append_below B (mul_pos hr hb) (mul_lt_of_lt_one_left hb hr') hbB
  have hp := decay_pos j
  have ha : 0 < r * decay j * b / 32 := by positivity
  let U := panel z j ha hb
  refine ⟨T ++ U,C,fun _ _ h => h.inl U,?_,?_,?_,?_⟩
  · obtain ⟨η,hη,back⟩ := old
    refine ⟨min η (log 2),lt_min hη (log_pos (by norm_num)),?_⟩
    intro x hx l
    rw [hc] at hx
    rcases hx with hx|hx
    · refine ⟨_,(U.has l).inr T,fun y hy near => ?_⟩
      exact foot j hr hb hx hy (le_min_iff.mp near).2
    · obtain ⟨t,ht,hold⟩ := back x hx l
      have small : tilt (j+1) ≤ slope 0 := by
        apply le_trans (tilt_high (j+1))
        norm_num [Windows.slope,decay]
      exact ⟨_,ht.inl U,fun y hy near =>
        (mul_le_mul_of_nonneg_right small hy.le).trans (hold y hy (le_min_iff.mp near).1)⟩
  · intro x hx
    rw [hc] at hx
    exact hx.elim (fun hx => hx.2.trans_lt hbu) (below x)
  · rw [len,log_mul hr.ne' hb.ne']
    unfold r
    rw [log_exp]
    ring
  · have ab : r*decay j*b/32 ≤ b := by
      have e := (mul_le_of_le_one_left hp.le hr'.le).trans (decay_one j)
      linarith only [mul_le_of_le_one_left hb.le e,hb]
    refine (purchase T V P z j ha hb ab).trans_eq ?_
    rw [log_div (by positivity) (by norm_num), log_mul (by positivity) hb.ne',log_mul hr.ne' hp.ne']
    unfold bill r decay
    rw [log_exp,log_exp]
    ring

#print axioms patch
end OrbArithmetic.Width
