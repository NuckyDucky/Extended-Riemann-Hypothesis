import ResidualPayoff

/-! ## Correct answers use distinct messages inside a class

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

def Reads (g : E → Y) (z : E → S) (A : Set S) (c : E → X) (ok : Set E) : Prop :=
  ∀ u v, u ∈ ok → v ∈ ok → z u ∈ A → z v ∈ A → g u = g v → c u = c v → z u = z v

def good (q : Lift g z D) (A : Set S) (ok : Set E) (e : E) : Finset S :=
  (Finset.univ.filter (· ∈ A ∩ block g z e)).filter (fun s => q.rep s e ∈ ok)

variable {c : E → X} {ok : Set E}

theorem good_inj (q : Lift g z D) (h : Reads g z A c ok) (e : E) :
    Set.InjOn (fun s => c (q.rep s e)) ↑(good q A ok e) := by
  intro s hs t ht eq
  obtain ⟨ha,hs'⟩ := Finset.mem_filter.mp hs
  obtain ⟨hb,ht'⟩ := Finset.mem_filter.mp ht
  obtain ⟨as',as''⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨at',at''⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨gs,zs⟩ := q.match_on s e as''
  obtain ⟨gt,zt⟩ := q.match_on t e at''
  exact zs.symm.trans ((h _ _ hs' ht' (zs.symm ▸ as') (zt.symm ▸ at')
    (gs.trans gt.symm) eq).trans zt)

theorem good_count (q : Lift g z D) (h : Reads g z A c ok) (e : E) :
    (good q A ok e).card ≤ Nat.card (Set.range c) := by
  have eq := Finset.card_image_of_injOn (good_inj q h e)
  rw [← eq,Nat.card_coe_set_eq,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.finite_range c)
  intro x hx
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,rfl⟩

def win (ok : Set E) (e : E) : ℝ := if e ∈ ok then 1 else 0

theorem success (q : Lift g z D) (hd : 0 ≤ D) (h : Reads g z A c ok) :
    total q A (win ok) ≤ D * Nat.card (Set.range c) := by
  refine total_uniform q hd A _ (fun e => by unfold win; split <;> norm_num) (fun e => ?_)
  unfold win
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (good_count q h e)

#print axioms good_inj
#print axioms good_count
#print axioms success
end OrbArithmetic.Residual
