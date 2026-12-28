import ResidualCells

/-! ## A refinement reuses its indices across externally known answers

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

/-- The first component is mandatory. The second is supplied outside the
observation system. The sender may transmit M different messages. -/
structure Plan (z : E → S) (g : E → Y) (u : S → I) (f : S → T) (M : ℕ) where
  send : E → Fin M
  kept : ∀ e e', g e = g e' → u (z e) = u (z e')
  finish : ∀ e e', g e = g e' → f (z e) = f (z e') → send e = send e' → z e = z e'

variable [Fintype S]

abbrev Tags (u : S → I) (f : S → T) (M : ℕ) := (i : I) × Fin (slotsFor u f M i)

theorem refine_cells (u : S → I) (f : S → T) (hm : 0 < M) :
    ∃ g : S → Tags u f M, Nonempty (Plan id g u f M) := by
  have he (i : I) (t : T) :
      Nonempty (cell u f i t ↪ Fin (slotsFor u f M i) × Fin M) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact (cell_le u f i t).trans (units_cover hm)
  let k (i : I) (t : T) := Classical.choice (he i t)
  let code (s : S) := k (u s) (f s) ⟨s,rfl,rfl⟩
  let tag (s : S) : Tags u f M := ⟨u s,(code s).1⟩
  refine ⟨tag,⟨fun s => (code s).2,fun _ _ h => congrArg Sigma.fst h,?_⟩⟩
  intro s s' ht hf hm'
  have eq : u s = u s' := congrArg Sigma.fst ht
  change f s = f s' at hf
  have aux : ∀ i t (a : u s = i) (b : f s = t),
      (⟨i,(k i t ⟨s,a,b⟩).1⟩ : Tags u f M) = tag s ∧
      (k i t ⟨s,a,b⟩).2 = (code s).2 := by
    intro i t a b
    subst i
    subst t
    exact ⟨rfl,rfl⟩
  obtain ⟨h₁,h₂⟩ := aux _ _ eq hf
  have h₃ : (k (u s') (f s') ⟨s,eq,hf⟩).1 = (code s').1 :=
    eq_of_heq (Sigma.mk.inj (h₁.trans ht)).2
  exact congrArg Subtype.val ((k (u s') (f s')).injective
    (Prod.ext h₃ (h₂.trans hm')))

variable [Fintype I]

theorem tags_card (u : S → I) (f : S → T) (M : ℕ) :
    Fintype.card (Tags u f M) = width u f M := by
  simp only [Tags,Fintype.card_sigma,Fintype.card_fin,width]

theorem coding (u : S → I) (f : S → T) (hm : 0 < M) :
    ∃ g : S → Fin (width u f M), Nonempty (Plan id g u f M) := by
  obtain ⟨g,⟨h⟩⟩ := refine_cells u f hm
  let e := Fintype.equivFinOfCardEq (tags_card u f M)
  exact ⟨e ∘ g,⟨h.send,fun _ _ eq => h.kept _ _ (e.injective eq),
    fun _ _ eq => h.finish _ _ (e.injective eq)⟩⟩

#print axioms refine_cells
#print axioms tags_card
#print axioms coding
end OrbArithmetic.Residual
