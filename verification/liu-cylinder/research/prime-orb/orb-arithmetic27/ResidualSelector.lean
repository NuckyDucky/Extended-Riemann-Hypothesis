import ResidualPurchase

/-! ## One paid choice for an entire array of blocks

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Selector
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


open OrbArithmetic.Channel OrbArithmetic.Residual
open FieldTarget.WordTrial
variable {I S : Type} [Fintype I] {k D : ℕ} {c : Fin k → S → ℕ}
  {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}

/-- A block may depend on the complete word. The same plan is used at every block. -/
def work (c : Fin k → S → ℕ) (z : I → S) (j : Fin k) : ℕ :=
  ∑ u, c j (z u)

theorem best (hk : 0 < k) (c : Fin k → S → ℕ) (z : I → S) :
    ∃ j, ∀ v, work c z j ≤ work c z v := by
  have hn : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (work c z) hn
  exact ⟨j,fun v => hj v (Finset.mem_univ v)⟩

def pick (hk : 0 < k) (c : Fin k → S → ℕ) (z : I → S) : Fin k :=
  Classical.choose (best hk c z)

theorem bound (hk : 0 < k) (cost : ∀ x, ∑ j, c j x ≤ D) (z : I → S) :
    k * work c z (pick hk c z) ≤ Fintype.card I * D := by
  have le (v : Fin k) : work c z (pick hk c z) ≤ work c z v :=
    Classical.choose_spec (best hk c z) v
  calc
    _ = ∑ _ : Fin k, work c z (pick hk c z) := by simp
    _ ≤ ∑ j, work c z j := Finset.sum_le_sum fun j _ => le j
    _ = ∑ u, ∑ j, c j (z u) := Finset.sum_comm
    _ ≤ ∑ _ : I, D := Finset.sum_le_sum fun u _ => cost _
    _ = _ := by simp

variable [Finite E] [Nonempty E] [Fintype ι]

theorem buy (hn : 0 < n) (red : IsReduction (H.global i) Q.res J)
    {b r : ℝ} (low : LowOK V n a b r) (p : E → Fin k) :
    Extension (H.restrict i) J V a n (log k / n / 100)
      (V.withLows a ⊔ View.copy finalSite p) := by
  let inst : Nonempty (Fin k) := ⟨p (Classical.arbitrary E)⟩
  have h := ceiling red low (id : Fin k → Fin k) p
  rw [price, Set.range_id, Nat.card_univ, Nat.card_fin, Function.id_comp] at h
  exact read p h hn

/-- One selection for the entire array, stored exactly once at the final site. -/
theorem purchased (hn : 0 < n) (red : IsReduction (H.global i) Q.res J)
    {b r : ℝ} (low : LowOK V n a b r) (hk : 0 < k)
    (cost : ∀ x, ∑ j, c j x ≤ D) (z : E → I → S) :
    ∃ (U : View Plane E) (p : E → Fin k),
      Extension (H.restrict i) J V a n (log k / n / 100) U ∧
      U.center.Holds finalSite p ∧
      (∀ e, p e = pick hk c (z e)) ∧
      ∀ e, k * work c (z e) (p e) ≤ Fintype.card I * D := by
  let p := pick hk c ∘ z
  exact ⟨_,p,buy hn red low p,augment _ p,fun _ => rfl,fun e => bound hk cost (z e)⟩

#print axioms best
#print axioms bound
#print axioms buy
#print axioms purchased
end OrbArithmetic.Selector
