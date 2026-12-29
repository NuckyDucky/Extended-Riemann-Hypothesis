import PrimeOrbTwo29
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Choosing short columns separately at different letters

The basis step follows the principle of FieldTarget.CylinderTest.select_basis
in CylinderRank.lean. We pad with zero columns and use its consequence
before contracting the two factors. No simultaneous rational change of
basis at distinct letters is assumed.
-/
noncomputable section
namespace PrimeOrb.Fibres
open PrimeOrb.Flags
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Ordered (Steps earlier tri card_steps twice_tri)
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500
variable {w b h m l r : ℕ} {P Q : Type}



variable {I J : Type} [Fintype I] [Fintype J]

def rank (M : J → I → ℤ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j i => (M j i : ℚ))))

def Restores {K : Type} (M : J → I → ℤ) (V : K → I → ℤ) : Prop :=
  ∀ f : I → ℤ, (∀ i, ∑ a, f a * V i a = 0) → ∀ j, ∑ a, f a * M j a = 0

theorem choose_rows (M : J → I → ℤ) (bound : ∀ j i, |M j i| ≤ 2^w) (n : ℕ) :
    ∃ V : Fin n → I → ℤ, (∀ j i, |V j i| ≤ 2^w) ∧ (rank M ≤ n → Restores M V) := by
  classical
  let v : J → I → ℚ := fun j i => M j i
  obtain ⟨K,a,inj,sp,li⟩ := exists_linearIndependent' ℚ v
  let _ : Fintype K := Fintype.ofInjective a inj
  have card : Fintype.card K = rank M := by
    rw [← finrank_span_eq_card li,sp]
    rfl
  let e := Fintype.equivFin K
  let V : Fin n → I → ℤ := fun j =>
    if h : j.val < Fintype.card K then M (a (e.symm ⟨j.val,h⟩)) else 0
  refine ⟨V,?_,?_⟩
  · intro j i
    dsimp only [V]
    split
    · exact bound _ _
    · simp
  · intro cap f kill j
    have hk : Fintype.card K ≤ n := card.trans_le cap
    have zero (k : K) : ∑ i, f i * M (a k) i = 0 := by
      have h := kill ⟨(e k).val,lt_of_lt_of_le (e k).isLt hk⟩
      simpa only [V,dif_pos (e k).isLt,Fin.eta,Equiv.symm_apply_apply] using h
    have h : v j ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
      rw [sp]
      exact Submodule.subset_span (Set.mem_range_self j)
    have hh : ∑ i, (f i : ℚ) * v j i = 0 := by
      refine Submodule.span_induction
        (p := fun x _ => ∑ i, (f i : ℚ) * x i = 0) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨k,rfl⟩
        change ∑ i, (f i : ℚ) * (M (a k) i : ℚ) = 0
        exact_mod_cast zero k
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,hy,zero_add]
      · intro c x _ hx
        simp only [Pi.smul_apply,smul_eq_mul]
        simp_rw [mul_left_comm (↑(f _) : ℚ) c]
        rw [← mul_sum,hx,mul_zero]
    dsimp only [v] at hh
    exact_mod_cast hh

def atLetter (A : P → Form w) (u : Label w) (i : P) (a : Label w) := A i a u
def whole (U : Q → Form w) (i : Q) (p : Pair w) := U i p.1 p.2

def controls {P' : Type} (A : P → Form w) (V : P' → Form w) (d : Fin m → Label w) :=
  ∀ k, Restores (atLetter A (d k)) (atLetter V (d k))

theorem letters [Fintype P] (A : P → Form w) (bound : ∀ j a u, |A j a u| ≤ 2^w) (n : ℕ) :
    ∃ V : Fin n → Form w, (∀ j a u, |V j a u| ≤ 2^w) ∧
      ∀ u, rank (atLetter A u) ≤ n → Restores (atLetter A u) (atLetter V u) := by
  choose M hm ok using fun u => choose_rows (atLetter A u) (fun j a => bound j a u) n
  exact ⟨fun j a u => M u j a,fun j a u => hm u j a,ok⟩

theorem all_rows [Fintype Q] (U : Q → Form w) (bound : ∀ j a u, |U j a u| ≤ 2^w)
    {n : ℕ} (small : rank (whole U) ≤ n) :
    ∃ V : Fin n → Form w, (∀ j a u, |V j a u| ≤ 2^w) ∧ Restores (whole U) (whole V) := by
  obtain ⟨V,hv,ok⟩ := choose_rows (whole U) (fun j p => bound j p.1 p.2) n
  exact ⟨fun i a u => V i (a,u),fun i a u => hv i (a,u),ok small⟩

theorem lift_before {P' Q' : Type}
    {A B : P → Form w} {U : Q → Form w} {A' B' : P' → Form w} {U' : Q' → Form w}
    {x : Columns w m} {d c : Fin m → Label w} {z : Data w m}
    (a : controls A A' d) (s : controls B B' c) (u : Restores (whole U) (whole U'))
    (hx : Frame A' d x c b) (hz : Good A' B' U' d c x z h) :
    Frame A d x c b ∧ Good A B U d c x z h := by
  refine ⟨⟨hx.bound,hx.pivot,hx.zeros,?_⟩,⟨hz.bound,hz.active,?_,?_,?_,hz.cross⟩⟩
  · exact fun j i k => a k (x j) (fun i' => hx.kill j i' k) i
  · exact u (mask d x z) hz.kill
  · exact fun j k le => a k (Y z j) (hz.ordY j k le)
  · exact fun j k le => s k (G z j) (hz.ordG j k le)

end PrimeOrb.Fibres
end
#print axioms PrimeOrb.Fibres.choose_rows
#print axioms PrimeOrb.Fibres.letters
#print axioms PrimeOrb.Fibres.all_rows
#print axioms PrimeOrb.Fibres.lift_before
