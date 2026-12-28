import Batteries.Tactic.OpenPrivate
import WingCircuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract

/-! ## Extracting high seeds from the unchanged walls

Adapted from Resonance/Seed/Extract, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Project the two branches to the original packet theorem. The input corner does not occur in that theorem.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open NumberField OAI.NumberTheory.Transcendence.Tensor
open private Resonance.Extract.of_packets Resonance.Extract.flipY Resonance.Extract.flipY_out from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

private def old {R : Type} (b : Branch p n E R) : Resonance.Branch p n E R :=
  ⟨b.x,b.y,b.w⟩

/-- There is a raw seed bank for the leading output of the last multiplication. -/
theorem Fork.Final.seed
    {s : Setup p V n (𝓞 K × 𝓞 K)} {f : Fork p n E (𝓞 K × 𝓞 K)} (hf : f.Final s)
    {H : ℝ} (hfst : BranchNarrow f.fst H) (hsnd : BranchNarrow f.snd H)
    (hwidth : H ≤ Real.log m ^ C) (hk : p.k = q) (hsize : p.B ^ 2000 ≤ (m : ℝ) ^ C) :
    ∃ bank : SeedBank K n E, bank.Raw q m C V (lead (f.raw s.ctrl p.k)) := by
  let φ := RingHom.fst (𝓞 K) (𝓞 K)
  let F := f.map φ
  rw [show lead = sigMap φ from rfl, ← Fork.map_raw]
  obtain ⟨_, _, _, _, hv⟩ := hf.map φ (V' := V) le_rfl
  -- True = permuted branch, false = subtracted branch.
  let g : Bool → Resonance.Branch p n E (𝓞 K) := fun b ↦ cond b (old F.fst) (Resonance.Extract.flipY (old F.snd))
  refine Resonance.Extract.of_packets hk hsize s.walls g (fun b ↦ cond b s.ctrl 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|_) i
    · exact (hv.snd.held_x i).mono le_sup_right
    · exact (hv.fst.held_x i).mono le_sup_right
  · rintro (_|_) i
    · exact ((hv.snd.held_y i).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_y i).mono le_sup_right
  · rintro (_|_) i j l
    · exact ((hv.snd.held_w i j l).mono le_sup_right).postcomp (-·)
    · exact (hv.fst.held_w i j l).mono le_sup_right
  · rintro (_|_)
    · exact fun z _ ↦ V.center.holds_const z 1
    · exact s.hctrl
  · rintro (_|_) i j
    · change ∑ l, -(f.map φ).snd.w i j l = _ * -_
      rw [Finset.sum_neg_distrib, hv.snd.sum_w, mul_neg]
      rfl
    · exact hv.fst.sum_w _ _
  · rintro (_|_) i j e
    · exact (hsnd.1 i j e).1.mono hwidth
    · exact (hfst.1 i j e).1.mono hwidth
  · rintro (_|_) i j e
    · exact (hsnd.2 i j e).1.neg.mono hwidth
    · exact (hfst.2 i j e).1.mono hwidth
  · rw [Fintype.sum_bool, Fork.raw, sub_eq_add_neg]
    exact congrArg (_ + ·) (Resonance.Extract.flipY_out (old F.snd)).symm

#print axioms Fork.Final.seed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
