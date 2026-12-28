import MirrorAlphabet
/- Successive readings suggested in ConditionalMirrorReadings.md.
Work with actual centered prices and worst-case conditional counts.
No identification of price with a probabilistic entropy is used. -/
noncomputable section
namespace Mirror23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

variable {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E] [Nonempty E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q))

variable {D X : Type}
def readable (z : E → X) :=
  ∀ e f, input s e = input s f → output s e = output s f → z e = z f

def stage (V : View Plane E) (z : E → X) := V ⊔ View.copy tip z

omit [Nonempty E] [Finite E] [Fact q.Prime] in
lemma knows {z : E → X} (h : readable s z) : V.center.HoldsOn p.Kcom z := by
  intro t ht
  have x : V.center.Holds t (input s) :=
    View.Holds.pi (x := s.Y) fun j => s.hY j _ (p.Kcom_le_Kin ht)
  have y : V.center.Holds t (output s) :=
    View.Holds.pi (x := s.b) fun j => s.held_b j _ ht
  exact x.combine y h

/-- Reveal a code at an enlarged view, charging only its own alphabet. -/
theorem reveal_step {W : View Plane E} (hw : V ≤ W)
    (u : E → D) (z : E → X) [Finite X] (hz : readable s z)
    (decode : (stage W z).center.Holds tip u) :
    J.center (stage W u) - J.center W ≤ bill (-p.W) * log (Nat.card X) := by
  have hz' := (knows s hz).mono (View.center_mono hw)
  have cost := J.center_reveal_width W z (Cell.seg (base (-p.W))) {tip}
    (hz'.subset (Cell.seg_le.mpr (left_mem p)))
  rw [View.copies_singleton,Cell.hull_singleton] at cost
  have m : J.center (stage W u) ≤ J.center (stage W z) :=
    (J.center_mono (sup_le_sup (show W ≤ stage W z from le_sup_left)
      (le_refl (View.copy tip u)))).trans_eq (J.center_sup_copy decode)
  unfold stage at m ⊢
  unfold bill
  linarith only [cost,m]

/-- Bound the next price increment by a conditional code, with the
input and earlier observations available for free at the mirror site. -/
theorem after_read [Finite D] [Nonempty D] [Finite X]
    {W : View Plane E} (hw : V ≤ W) (a : E → D) (u : E → X)
    (ha : readable s a) (hu : readable s u) (given : W.center.Holds tip a) :
    ∃ t, J.center (stage W u) - J.center W ≤
      bill (-p.W) * log (Nat.card (HiddenRange.fiber (fun e => (input s e,a e)) u t)) := by
  let f := fun e => (input s e,a e)
  obtain ⟨t,z,hz⟩ := HiddenRange.ranked f u
  refine ⟨t,reveal_step s J hw u z ?_ ?_⟩
  · intro e g h k
    exact (hz e g (Prod.ext h (ha e g h k))).mpr (hu e g h k)
  have old : W.center.Holds tip f :=
    ((held_input s).mono (View.center_mono hw)).pair given
  have here : (stage W z).center.Holds tip z :=
    (View.has_copy _ _).holds.mono (le_sup_right.trans (stage W z).le_center)
  exact (old.mono (View.center_mono le_sup_left)).combine here
    (fun e g he => (hz e g he).mp)

/-- Lower bound for the actual price already captured, even when the
partial signal leaves some ambiguity in the output. -/
theorem partial_price [Finite D] [Nonempty D] (a : E → D) (ha : readable s a)
    (h : s.MirrorBudget J) :
    ∃ t, n * (log q*c - (p.B^110)⁻¹) ≤
      J.center (stage V a) - J.center V +
      bill (-p.W) * log (Nat.card
        (HiddenRange.fiber (fun e => (input s e,a e)) (output s) t)) := by
  have here : (stage V a).center.Holds tip a :=
    (View.has_copy _ _).holds.mono (le_sup_right.trans (stage V a).le_center)
  obtain ⟨t,k⟩ := after_read s J (W := stage V a) le_sup_left a (output s) ha
    (fun _ _ _ h => h) here
  have m := J.center_mono (show stage V (output s) ≤ stage (stage V a) (output s)
    from sup_le_sup le_sup_left le_rfl)
  change _ ≤ J.center (stage V (output s)) - J.center V at h
  rw [exact_cone] at h
  exact ⟨t,by linarith only [m,k,h]⟩

#print axioms after_read
#print axioms partial_price
end Mirror23
