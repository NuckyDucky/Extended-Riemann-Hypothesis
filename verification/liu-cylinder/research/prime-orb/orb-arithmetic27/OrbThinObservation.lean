import OrbThinCarry
import Orb81

/-!
## The original signed observation on the shorter carrier

The cost calculation here specializes the argument of SignWord.fiber_bound
to any chosen Plan. The display is the original cyclic pulse.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)
open OrbArithmetic.Windows (tail tail_large)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable (U : Plan)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

variable {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {n m D : ℕ} {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
variable {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
variable {r : ReadFrame}

def words (Q : DigitPrime K) (m : ℕ) (y : Fin n → E → 𝓞 K) (e : E) (j : Fin n) :=
  word U Q m (y j e)

/-- Charge at most the size of a supplement revealed at the same site. -/
theorem observed (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (f : (Fin n → Word U) → X) {M : ℕ}
    (bound : ∀ x, Nat.card {w // f w = x} ≤ M) :
    gain H J V a (visible U Q m y) - rate r * log M / n ≤
      jointGain H J V a n (f ∘ words U Q m y) := by
  classical
  have em (x : X) : Nonempty ({w // f w = x} ↪ Fin M) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using bound x
  let b (x : X) := Classical.choice (em x)
  let code (v : Fin n → Word U) := b (f v) ⟨v,rfl⟩
  have dec : ∀ v w, f v = f w → code v = code w → v = w := by
    intro v w h h'
    change b (f v) ⟨v,rfl⟩ = b (f w) ⟨w,rfl⟩ at h'
    have he : b (f w) ⟨v,h⟩ = b (f w) ⟨w,rfl⟩ := by
      refine Eq.trans ?_ h'
      exact (show ∀ x (p : f v = x), b x ⟨v,p⟩ = b (f v) ⟨v,rfl⟩ by
        intro x p
        subst x
        rfl) _ h
    exact congrArg Subtype.val ((b (f w)).injective he)
  let z := words U Q m y
  let W := V.withLows a ⊔ View.copy finalSite (f ∘ z)
  have hi : V ≤ W := le_sup_left.trans le_sup_left
  have hz : V.center.HoldsOn r.cell z := by
    refine View.holdsOn_hull_iff.mpr fun u hu => View.Has.holds ?_
    intro e e' h
    funext j
    exact congrArg (word U Q m) (hx j u hu h)
  have hheld := (hz.map code).mono (View.center_mono hi)
  have h := J.center_reveal_width W (code ∘ z) r.cell {finalSite} hheld
  rw [View.copies_singleton,Cell.hull_singleton,Nat.card_fin] at h
  have hle : V.withFinal a (visible U Q m y) ≤ W ⊔ View.copy finalSite (code ∘ z) := by
    intro u e e' he
    refine ⟨he.1.1, fun hu => ?_⟩
    have eq := dec (z e) (z e') (he.1.2 hu) (he.2 hu)
    funext j
    exact congrArg (fun t : Word U => (t.val : 𝓞 K)) (congrFun eq j)
  have hp := (J.center_mono hle).trans h
  unfold W z at hp
  unfold gain jointGain rate
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination hp

theorem signed [NeZero n] (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (hg : floorPrice U Q D r ≤ gain H J V a (visible U Q m y))
    (e : Signed.Packing 3 U.bits) :
    rate r * (54 * ↑(U.bits / 81 : ℕ)) * log 2 - err U Q D ≤
      jointGain H J V a n (Signed.report e ∘ words U Q m y) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := observed U (H := H) (J := J) (a := a) (m := m) hx
    (Signed.report (n := n) e) (Signed.ambiguity e)
  rw [loss81] at h
  refine le_trans ?_ h
  rw [le_sub_comm,div_le_iff₀ hn]
  unfold floorPrice at hg
  linear_combination (n : ℝ) * hg

#print axioms signed
end OrbArithmetic.Thin
