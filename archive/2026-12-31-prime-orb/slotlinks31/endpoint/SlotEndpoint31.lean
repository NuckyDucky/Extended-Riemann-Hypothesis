import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
The two archived interfaces are copied into a separate namespace so the finite
calculation needs only Mathlib. No application to imported project constants
is claimed here.
-/
namespace PrimeOrb.SlotEndpoint31

-- work/grand-rh-publish/lean/SuperZeta/FieldWeights.lean:85–88,113–114.
def branch {K : Type*} [CommRing K] (r x : K) : K :=
  (310+930*r)*(x*x) + (-579-366*r)*x + (277-1318*r)

def branchDisc {K : Type*} [CommRing K] (r : K) : K := -5045155 + 1027708*r

noncomputable def rootCount (p : ℕ) [NeZero p] (r : ZMod p) : ℕ :=
  (Finset.univ.filter (fun x : ZMod p => branch r x = 0)).card

-- work/phase-probe-orb29/Probe18.lean:9–10, ProbeSix18.lean:8 (slot o).
def selected (p : ℕ) (r : ℤ) : Prop :=
  ∃ a d : ℤ, 2*a^2+a*d+3*d^2 = (p:ℤ) ∧ 9 ∣ r*a-d

def Q1 (a d : ℤ) : ℤ := 2*a^2+a*d+3*d^2

theorem slot_o :
    Nat.Prime 41 ∧ Q1 2 3 = 41 ∧ (9:ℤ) ∣ 6*2-3 ∧ selected 41 6 :=
  ⟨by decide, by decide, by decide, 2, 3, by decide, by decide⟩

theorem gaussian_marks_41 :
    ((9 : ZMod 41)^2 = -1 ∧ 5+4*(9 : ZMod 41) = 0) ∧
    ((32 : ZMod 41)^2 = -1 ∧ 5-4*(32 : ZMod 41) = 0) ∧
    -(9 : ZMod 41) = 32 ∧
    branchDisc (9 : ZMod 41) ≠ 0 ∧ branchDisc (32 : ZMod 41) = 0 := by decide

-- The roots 28 and 13 come from the old HasseCover charts 2/3 and 51/26.
theorem chart_roots :
    3*(28 : ZMod 41) = 2 ∧ 26*(13 : ZMod 41) = 51 ∧
    branch (9 : ZMod 41) 8 = 0 ∧ branch (9 : ZMod 41) 28 = 0 ∧
    branch (32 : ZMod 41) 13 = 0 ∧
    310+930*(32 : ZMod 41) ≠ 0 ∧
    2*(310+930*(32 : ZMod 41))*13 + (-579-366*32) = 0 := by decide

set_option maxHeartbeats 1000000 in
theorem root_counts_41 : rootCount 41 9 = 2 ∧ rootCount 41 32 = 1 := by decide

theorem endpoint :
    (Nat.Prime 41 ∧ Q1 2 3 = 41 ∧ (9:ℤ) ∣ 6*2-3 ∧ selected 41 6) ∧
    (((9 : ZMod 41)^2 = -1 ∧ 5+4*(9 : ZMod 41) = 0) ∧
     ((32 : ZMod 41)^2 = -1 ∧ 5-4*(32 : ZMod 41) = 0) ∧
     -(9 : ZMod 41) = 32 ∧
     branchDisc (9 : ZMod 41) ≠ 0 ∧ branchDisc (32 : ZMod 41) = 0) ∧
    (3*(28 : ZMod 41) = 2 ∧ 26*(13 : ZMod 41) = 51 ∧
     branch (9 : ZMod 41) 8 = 0 ∧ branch (9 : ZMod 41) 28 = 0 ∧
     branch (32 : ZMod 41) 13 = 0 ∧
     310+930*(32 : ZMod 41) ≠ 0 ∧
     2*(310+930*(32 : ZMod 41))*13 + (-579-366*32) = 0) ∧
    (rootCount 41 9 = 2 ∧ rootCount 41 32 = 1) ∧
    (rootCount 41 9 : ℤ)-1 = 1 ∧ (rootCount 41 32 : ℤ)-1 = 0 := by
  refine ⟨slot_o, gaussian_marks_41, chart_roots, root_counts_41, ?_⟩
  rw [root_counts_41.1, root_counts_41.2]
  decide

#print axioms slot_o
#print axioms gaussian_marks_41
#print axioms chart_roots
#print axioms root_counts_41
#print axioms endpoint
end PrimeOrb.SlotEndpoint31
