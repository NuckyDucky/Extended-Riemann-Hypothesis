import PaintedMatrixTurn
import TurnOrder
import PrimeCylinderMatrix

/-!
# Turn directions and chronology from the painted path

The two marks bracketing p determine a permutation. At a selected turn
the image of slot zero determines this permutation on *all three* slots.
The two directions enter the upper triangular cylinder matrix separately.
Its top right entry counts right-before-left pairs, with arbitrary weights.
-/

namespace CylinderBand.Order

open PrimeHorn FieldTarget FieldTarget.PrimePairs FieldTarget.PrimePairs.ClassReadout
open CylinderBand.Twelve FieldTarget.PrimePairs.CylinderMatrix

noncomputable section

local instance (priority := 5000) : DecidableEq (Fin 3) := instDecidableEqFin 3

theorem turn_step :
    ∀ g : Equiv.Perm (Fin 3), s3StandardTrace g = -1 →
      ∀ i : Fin 3, g i = if g 0 = 1 then i + 1 else i + 2 := by
  intro g hg
  rw [s3StandardTrace, sub_eq_iff_eq_add, neg_add_cancel, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hg
  have hnf (i : Fin 3) : g i ≠ i := hg (Finset.mem_univ i)
  have aux : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      a = (if a = 1 then (0 : Fin 3) + 1 else 0 + 2) ∧
      b = (if a = 1 then (1 : Fin 3) + 1 else 1 + 2) ∧
      c = (if a = 1 then (2 : Fin 3) + 1 else 2 + 2) := by decide +kernel
  obtain ⟨h0, h1, h2⟩ := aux (g 0) (g 1) (g 2) (hnf 0) (hnf 1) (hnf 2)
    (g.injective.ne (by decide +kernel)) (g.injective.ne (by decide +kernel))
    (g.injective.ne (by decide +kernel))
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

open scoped Classical
variable (P : PlaceChoices) {p : ℕ}

theorem matrixTurn_trace (hp : Nat.Prime p) (h23 : 23 < p) (ht : matrixTurn P p = 1) :
    decodedPrimeTrace P p = -1 := by
  rw [matrixTurn_eq P hp h23] at ht
  have h : kindAt P p = .turn := by split at ht <;> simp_all
  have hc : signedPrimeCoefficient P p = 1 := by
    rcases possible P p with ha | ha | ha
    · simp [kindAt, ha] at h
    · simp [kindAt, ha] at h
    · exact ha
  rcases decoded_three_values P p with hh | hh | hh
  · exact hh
  all_goals norm_num [signedPrimeCoefficient, hp, h23.ne', hh] at hc

theorem painted_turn (hp : Nat.Prime p) (h23 : 23 < p) (ht : matrixTurn P p = 1) (i : Fin 3) :
    readStep (paintedPath (sexticStep P) p) (paintedPath (sexticStep P) (p+1)) i =
      if rightTag P p then i + 1 else i + 2 := by
  simp only [rightTag, decide_eq_true_eq]
  exact turn_step _ (matrixTurn_trace P hp h23 ht) i

theorem matrixTurn_weight (hp : Nat.Prime p) (h23 : 23 < p) :
    primeFactor p * matrixTurn P p = 2 * classWeight P 1 .turn p := by
  rw [matrixTurn_eq P hp h23]
  by_cases hr : p % 12 = 1 <;> rcases possible P p with hc | hc | hc <;>
    norm_num [hr, hc, kindAt, classWeight, selected, Kind.mark, Kind.size]
  ring

variable (w : ℕ → ℝ)

def rightAt (p : ℕ) : ℝ := if rightTag P p then w p * matrixTurn P p else 0
def leftAt (p : ℕ) : ℝ := if rightTag P p then 0 else w p * matrixTurn P p

theorem bothAt (p : ℕ) :
    rightAt P w p + leftAt P w p = w p * matrixTurn P p ∧
    rightAt P w p * leftAt P w p = 0 := by
  cases h : rightTag P p <;> simp [rightAt, leftAt, h]

def turnEvent (p : ℕ) := event (rightAt P w p) (leftAt P w p)

theorem turnEvent_eq (p : ℕ) :
    turnEvent P w p = block (rightAt P w p) (leftAt P w p) 0 := by
  simp only [turnEvent, event, compose, zero_add, add_zero, (bothAt P w p).2]

theorem reversal (p q : ℕ) :
    (turnEvent P w p * turnEvent P w q) 0 2 - (turnEvent P w q * turnEvent P w p) 0 2 =
    (if rightTag P p = rightTag P q then 0
     else if rightTag P p then 1 else -1) *
       ((w p * matrixTurn P p) * (w q * matrixTurn P q)) := by
  rw [turnEvent, turnEvent, order_defect]
  cases hp : rightTag P p <;> cases hq : rightTag P q <;>
    simp [rightAt, leftAt, hp, hq, mul_comm]

def rightTotal (L : List ℕ) := (L.map (rightAt P w)).sum
def leftTotal (L : List ℕ) := (L.map (leftAt P w)).sum

def rightBeforeLeft : List ℕ → ℝ
  | [] => 0
  | p :: L => rightBeforeLeft L + rightAt P w p * leftTotal P w L

def trajectory : List ℕ → Mat
  | [] => block 0 0 0
  | p :: L => turnEvent P w p * trajectory L

theorem trajectory_eq (L : List ℕ) :
    trajectory P w L = block (rightTotal P w L) (leftTotal P w L) (rightBeforeLeft P w L) := by
  induction L with
  | nil => simp [trajectory, rightTotal, leftTotal, rightBeforeLeft]
  | cons p L ih =>
    rw [trajectory, turnEvent_eq, ih, compose]
    simp [rightTotal, leftTotal, rightBeforeLeft]

theorem append_pairs (L T : List ℕ) :
    rightBeforeLeft P w (L ++ T) =
      rightBeforeLeft P w L + rightBeforeLeft P w T + rightTotal P w L * leftTotal P w T := by
  induction L with
  | nil => simp [rightBeforeLeft, rightTotal]
  | cons p L ih =>
    simp only [List.cons_append, rightBeforeLeft, ih, leftTotal, rightTotal, List.map_append,
      List.map_cons, List.sum_append, List.sum_cons]
    ring

theorem reverse_pairs (L : List ℕ) :
    rightBeforeLeft P w L + rightBeforeLeft P w L.reverse =
      rightTotal P w L * leftTotal P w L := by
  induction L with
  | nil => simp [rightBeforeLeft, rightTotal, leftTotal]
  | cons p L ih =>
    rw [List.reverse_cons, append_pairs, rightBeforeLeft]
    have hr : rightTotal P w L.reverse = rightTotal P w L := by simp [rightTotal]
    rw [hr]
    have h0 := (bothAt P w p).2
    simp only [rightBeforeLeft, rightTotal, leftTotal, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at ih ⊢
    linarith only [ih, h0]

theorem totals_sort (S : Finset ℕ) :
    rightTotal P w (S.sort (· ≤ ·)) = ∑ p ∈ S, rightAt P w p ∧
    leftTotal P w (S.sort (· ≤ ·)) = ∑ p ∈ S, leftAt P w p := by
  unfold rightTotal leftTotal
  rw [← List.sum_toFinset _ (S.sort_nodup _), ← List.sum_toFinset _ (S.sort_nodup _),
    Finset.sort_toFinset]
  exact ⟨rfl, rfl⟩

def orderedProduct (S : Finset ℕ) := trajectory P w (S.sort (· ≤ ·))

theorem orderedProduct_mass (S : Finset ℕ) :
    orderedProduct P w S 0 1 + orderedProduct P w S 1 2 = ∑ p ∈ S, w p * matrixTurn P p := by
  rw [orderedProduct, trajectory_eq, (totals_sort P w S).1, (totals_sort P w S).2]
  change (∑ p ∈ S, rightAt P w p) + (∑ p ∈ S, leftAt P w p) = _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => (bothAt P w p).1

theorem orderedProduct_skew (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (h23 : ∀ p ∈ S, 23 < p) :
    orderedProduct P primeFactor S 0 1 - orderedProduct P primeFactor S 1 2 =
      skew (rightTag P) S P 1 := by
  rw [orderedProduct, trajectory_eq, (totals_sort P primeFactor S).1,
    (totals_sort P primeFactor S).2]
  change (∑ p ∈ S, rightAt P primeFactor p) - (∑ p ∈ S, leftAt P primeFactor p) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p h => ?_
  cases ht : rightTag P p <;> simp [rightAt, leftAt, ht, matrixTurn_weight P (hp p h) (h23 p h)]

end
end CylinderBand.Order

#print axioms CylinderBand.Order.turn_step
#print axioms CylinderBand.Order.matrixTurn_trace
#print axioms CylinderBand.Order.painted_turn
#print axioms CylinderBand.Order.matrixTurn_weight
#print axioms CylinderBand.Order.bothAt
#print axioms CylinderBand.Order.turnEvent_eq
#print axioms CylinderBand.Order.reversal
#print axioms CylinderBand.Order.trajectory_eq
#print axioms CylinderBand.Order.append_pairs
#print axioms CylinderBand.Order.reverse_pairs
#print axioms CylinderBand.Order.totals_sort
#print axioms CylinderBand.Order.orderedProduct_mass
#print axioms CylinderBand.Order.orderedProduct_skew
