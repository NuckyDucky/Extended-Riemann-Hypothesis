import OrbWebNonloop29
import OrbLoops29

/-! Six nonloop labels suffice for a four-site polygon. Loops are checked
inside W and retain their full contribution to the incident loads. -/
noncomputable section
namespace PrimeOrb.Trace29

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Web29
open scoped Classical
set_option maxHeartbeats 1400000

variable {w k C : ℕ} (Q : Polygon 4 w 4)

def entry (x : Bdy w 4) (p : Six Q.web) : ℤ :=
  Loops29.W Q x (unpackNonloop Q.web p) (unpackNonloop Q.web p)

theorem entry_bound (h : Q.Small C) (x : Bdy w 4) (p : Six Q.web) :
    |entry Q x p| ≤ 2^(2*C*w) :=
  Loops29.bound Q h x _ _

theorem trace (x : Bdy w 4) :
    Q.eval x = ∑ p : Six Q.web, entry Q x p := by
  rw [Loops29.diagonal]
  symm
  exact Equiv.sum_comp (nonloopEquiv Q.web).symm (fun p => Loops29.W Q x p p)

/-- The side labels are outermost, leaving the two diagonals inside. -/
theorem six_sums (x : Bdy w 4) :
    Q.eval x =
      ∑ a : Label (Q.web.d e01), ∑ b : Label (Q.web.d e12),
      ∑ c : Label (Q.web.d e23), ∑ d : Label (Q.web.d e03),
      ∑ u : Label (Q.web.d e02), ∑ v : Label (Q.web.d e13),
        entry Q x (a,b,c,d,u,v) := by
  rw [trace]
  simp only [Six, Fintype.sum_prod_type]

/-- Hypotheses in the order used by Routing29.two_diagonals.
The common cap may be smaller than the generic 32*w allowance. -/
theorem routing_inputs {m : ℕ} (load : ∀ i, Q.web.cost (inc i) ≤ m)
    (nc : Noncrossing (Q.web.Fat k)) :
    Q.web.d e01 + Q.web.d e03 + Q.web.d e02 ≤ m ∧
    Q.web.d e12 + Q.web.d e23 + Q.web.d e02 ≤ m ∧
    Q.web.d e01 + Q.web.d e12 + Q.web.d e13 ≤ m ∧
    Q.web.d e23 + Q.web.d e03 + Q.web.d e13 ≤ m ∧
    min (Q.web.d e02) (Q.web.d e13) < k :=
  ⟨(cost_zero_le Q.web).trans (load 0), (cost_two_le Q.web).trans (load 2),
   (cost_one_le Q.web).trans (load 1), (cost_three_le Q.web).trans (load 3),
   Web29.diagonal Q.web nc⟩

theorem small_routing_inputs (h : Q.Small C) (nc : Noncrossing (Q.web.Fat k)) :
    Q.web.d e01 + Q.web.d e03 + Q.web.d e02 ≤ 32*w ∧
    Q.web.d e12 + Q.web.d e23 + Q.web.d e02 ≤ 32*w ∧
    Q.web.d e01 + Q.web.d e12 + Q.web.d e13 ≤ 32*w ∧
    Q.web.d e23 + Q.web.d e03 + Q.web.d e13 ≤ 32*w ∧
    min (Q.web.d e02) (Q.web.d e13) < k :=
  routing_inputs Q h.load nc

#print axioms entry_bound
#print axioms trace
#print axioms six_sums
#print axioms routing_inputs
#print axioms small_routing_inputs
end PrimeOrb.Trace29
