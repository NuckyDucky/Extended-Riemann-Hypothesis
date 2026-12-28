import WidthSpectrum

/-! ## Price under a change of labels and independent observations

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

variable {K Y X U Z I : Type} [Field K] [Finite Y] [Finite U]
  {v : AbsoluteValue K ℝ} (J : PlanePrice v) (a : Finset Plane)

lemma price_respects (e : Y ≃ U) (f : Y → X) (g : U → Z)
    (h : ∀ x y, f x = f y ↔ g (e x) = g (e y)) :
    J.center (board a f) = J.center (board a g) := by
  rw [← J.center_comap_equiv _ e]
  congr 1
  ext u x y
  simp only [board,View.rel_comap,View.rel_sup, View.rel_copies, View.rel_copy,
    id_eq,e.injective.eq_iff,h]

lemma arbitrary (f : Y → X) (hf : Function.Injective f) :
    J.center (board a f) = wide a * log (Nat.card Y) := by
  have eq : board a f = View.copies (insert finalSite a) (id : Y → Y) := by
    ext u x y
    simp only [board,View.rel_sup,View.rel_copies,View.rel_copy,id_eq,hf.eq_iff,
      Finset.mem_insert,or_imp,and_comm]
  rw [eq,J.center_copies_width]

lemma pair [Nonempty Y] [Nonempty U] (f : Y → X) (g : U → Z) :
    J.center (board a (fun p : Y × U => (f p.1,g p.2))) =
      J.center (board a f) + J.center (board a g) := by
  rw [← J.center_prod]
  congr 1
  ext u p q
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨⟨fun i => congrArg Prod.fst (hx i),fun i => congrArg Prod.fst (hy i)⟩,
      ⟨fun i => congrArg Prod.snd (hx i),fun i => congrArg Prod.snd (hy i)⟩⟩
  · rintro ⟨⟨hx,hy⟩,⟨hu,hv⟩⟩
    exact ⟨fun i => Prod.ext (hx i) (hu i),fun i => Prod.ext (hy i) (hv i)⟩

lemma together [Fintype I] [Nonempty Y] {A : I → Type} (f : ∀ i, Y → A i) :
    J.center (board a (fun x : I → Y => fun i => f i (x i))) =
      ∑ i, J.center (board a (f i)) := by
  rw [← J.center_pi (A := fun _ : I => Y) (fun i => board a (f i))]
  congr 1
  ext u x y
  exact ⟨fun h i => ⟨fun p => congrFun (h.1 p) i,fun p => congrFun (h.2 p) i⟩,
    fun h => ⟨fun p => funext fun i => (h i).1 p,fun p => funext fun i => (h i).2 p⟩⟩

lemma repeated [Fintype I] [Nonempty Y] (f : Y → X) :
    J.center (board a (fun x : I → Y => fun i => f (x i))) =
      (Fintype.card I:ℝ) * J.center (board a f) := by
  rw [together (A := fun _ : I => X) J a (fun _ => f),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma delta (r : ReadFrame) :
    wide r.anchors - width r.anchors = rate r := by
  have hull : Cell.hull (insert finalSite r.anchors) =
      Cell.hull r.anchors ⊔ Cell.seg finalSite := by
    exact eq_of_forall_ge_iff fun _ => by simp only [Cell.hull_le, sup_le_iff,
      Cell.seg_le, Finset.forall_mem_insert, and_comm]
  unfold wide width rate ReadFrame.cell
  rw [hull]

lemma positive (r : ReadFrame) (hr : r.Good) : 0 < wide r.anchors := by
  have h : 0 < rate r := slope_pos.trans_le (rate_lower hr)
  rw [← delta] at h
  exact lt_of_le_of_lt (Cell.width_nonneg _) (sub_pos.mp h)

#print axioms price_respects
#print axioms arbitrary
#print axioms pair
#print axioms together
#print axioms repeated
#print axioms delta
#print axioms positive
end OrbArithmetic.Spectrum
