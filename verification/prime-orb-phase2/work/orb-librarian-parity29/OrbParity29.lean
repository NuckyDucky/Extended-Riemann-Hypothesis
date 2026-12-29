import OrbSix29

namespace PrimeOrb.Parity29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Six29
open PrimeOrb.Routing29 (Routes)
open Finset
noncomputable section

variable {w x y r h : ℕ} {M : ℤ}

/-- Only an odd, tight diagonal forces an extra outer bit in this routing. -/
def extra (x y r w : ℕ) : ℕ := if x+y+r = w then r%2 else 0

theorem zero_iff (load : x+y+r ≤ w) :
    Routes x y x y r w 0 ↔ r%2 = 0 ∨ x+y+r < w := by
  rw [Routing29.zero_iff load (by omega) (by omega) (by omega)]
  omega

/-- Exact feasible interval of residual widths, including r = 0. -/
theorem feasible (load : x+y+r ≤ w) :
    Routes x y x y r w h ↔ extra x y r w ≤ h ∧ h ≤ r := by
  rw [Routing29.routes_iff load (by omega) (by omega) (by omega)]
  unfold extra
  split <;> omega

theorem forced_one (load : x+y+r ≤ w) :
    (¬ Routes x y x y r w 0 ∧ Routes x y x y r w 1) ↔
      x+y+r = w ∧ r%2 = 1 := by
  rw [zero_iff load, feasible load]
  unfold extra
  split <;> omega

variable (F : Faces w x y x y r r)

/-- The full family has exactly 2^(r+h) indices. The exponent of every
term is zero and the face bound M is unchanged. -/
def Expansion (M : ℤ) (h : ℕ) : Prop :=
  ∃ T : Fin (2^(r+h)) → Term w, (∀ i, Height (T i) M) ∧
    ∀ a b c g, (∑ i, ∑ j, F.slice i j a b c g) =
      ∑ o, (T o).contract a b c g

theorem realize (route : Routes x y x y r w h) (hm : 0 ≤ M) (hf : F.Bounded M) :
    Expansion F M h := by
  obtain ⟨p,q,hpq,hw⟩ := route
  let pack : (Label p × Label q) × Label h ≃ Label r :=
    Fintype.equivOfCardEq (by
      simp only [Label,Fintype.card_prod,Fintype.card_fin,← pow_add,hpq])
  let idx : Fin (2^(r+h)) ≃ Label r × Label h :=
    Fintype.equivOfCardEq (by
      simp only [Label,Fintype.card_prod,Fintype.card_fin,← pow_add])
  choose T hT using outer F hw (le_max_left _ _) (le_max_left _ _)
    (le_max_right _ _) (le_max_right _ _) pack hm hf
  refine ⟨fun o => T (idx o),fun o => (hT (idx o)).2.2.1,?_⟩
  intro a b c g
  refine Eq.trans ?_ (idx.sum_comp (fun o => (T o).contract a b c g)).symm
  rw [sum_comm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← pack.sum_comp (fun i => F.slice i j a b c g),Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro l _
  rw [(hT (j,l)).2.2.2 a b c g]
  exact Fintype.sum_prod_type (fun ij => F.slice (pack (ij,l)) j a b c g)

theorem optimal_route (load : x+y+r ≤ w) (hm : 0 ≤ M) (hf : F.Bounded M) :
    Expansion F M (extra x y r w) := by
  refine realize F ?_ hm hf
  apply (feasible load).mpr
  unfold extra
  split <;> omega

/-- Uniform parity budget independent of any external threshold. -/
theorem parity (load : x+y+r ≤ w) (hm : 0 ≤ M) (hf : F.Bounded M) :
    Expansion F M (r%2) := by
  refine realize F ?_ hm hf
  exact ⟨r/2,r/2,by omega,by omega⟩

theorem no_extra (load : x+y+r ≤ w) (ok : r%2 = 0 ∨ x+y+r < w)
    (hm : 0 ≤ M) (hf : F.Bounded M) : Expansion F M 0 :=
  realize F ((zero_iff load).mpr ok) hm hf

/-- The odd case can send the larger half down the first path. -/
theorem spare (slack : x+y+r+1 ≤ w) (hm : 0 ≤ M) (hf : F.Bounded M) :
    ∃ T : Fin (2^r) → Term w, (∀ i, Height (T i) M) ∧
      ∀ a b c g, (∑ i, ∑ j, F.slice i j a b c g) =
        ∑ o, (T o).contract a b c g := by
  have route : Routes x y x y r w 0 :=
    ⟨r-r/2,r/2,by omega,by omega⟩
  exact realize F route hm hf

#print axioms zero_iff
#print axioms feasible
#print axioms forced_one
#print axioms realize
#print axioms optimal_route
#print axioms parity
#print axioms no_extra
#print axioms spare
end
end PrimeOrb.Parity29
