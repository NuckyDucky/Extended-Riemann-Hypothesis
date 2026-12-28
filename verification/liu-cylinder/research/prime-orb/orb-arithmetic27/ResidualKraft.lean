import ResidualCoins
import Mathlib.InformationTheory.Coding.Kraft

/-! ## Adaptive transcripts with variable stopping times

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

variable {S : Type} [Fintype E] [Fintype S] {D M : ℝ} {g : E → Y} {z : E → S}
  {q : Lift g z D} {A : Set S}

open InformationTheory
variable {Letter : Type} [Fintype Letter] [Nonempty Letter] {ok : Set E} {c : E → List Letter}

/-- The set of correct transcripts may depend on the first answer and
the whole free observation. Prefix-freeness is needed only inside such a class. -/
def Prefix (g : E → Y) (z : E → S) (A : Set S) (c : E → List Letter) (ok : Set E) : Prop :=
  ∀ e, IsPrefixFree (c '' {u | u ∈ ok ∧ z u ∈ A ∧ g u = g e})

def discount (c : E → List Letter) (ok : Set E) (u : E) : ℝ :=
  if u ∈ ok then (1 / (Fintype.card Letter:ℝ))^(c u).length else 0

omit [Fintype Letter] [Nonempty Letter] in
theorem good_prefix (q : Lift g z D) (h : Prefix g z A c ok) (e : E) :
    IsPrefixFree (↑((good q A ok e).image (fun s => c (q.rep s e))) : Set (List Letter)) := by
  have hs : (↑((good q A ok e).image (fun s => c (q.rep s e))) : Set (List Letter)) ⊆
      c '' {u | u ∈ ok ∧ z u ∈ A ∧ g u = g e} := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hs
    obtain ⟨ha',hs'⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨ga,za⟩ := q.match_on s e hs'
    exact ⟨_,⟨hb,za.symm ▸ ha',ga⟩,rfl⟩
  exact fun x hx y hy => h e x (hs hx) y (hs hy)

theorem kraft (q : Lift g z D) (hd : 0 ≤ D)
    (h : Reads g z A c ok) (pf : Prefix g z A c ok) :
    total q A (discount c ok) ≤ D := by
  suffices total q A (discount c ok) ≤ D * 1 by simpa using this
  refine total_uniform q hd A _ (fun u => by unfold discount; split <;> positivity) (fun e => ?_)
  have cost := (good_prefix q pf e).finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image (good_inj q h e)] at cost
  unfold discount
  rw [← Finset.sum_filter]
  exact cost

theorem kraft_average {R : Type} [Fintype R] {p : R → ℝ}
    (q : Lift g z D) (hd : 0 ≤ D) (hp : p ∈ laws R)
    (c : R → E → List Letter) (ok : R → Set E) (h : ∀ r, Reads g z A (c r) (ok r))
    (pf : ∀ r, Prefix g z A (c r) (ok r)) :
    total q A (average p (fun r => discount (c r) (ok r))) ≤ D :=
  mean_le q A hp _ fun r => kraft q hd (h r) (pf r)

#print axioms good_prefix
#print axioms kraft
#print axioms kraft_average
end OrbArithmetic.Residual
