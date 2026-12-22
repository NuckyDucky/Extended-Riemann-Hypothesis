import GreenSignEnvelope
import GreenStationary

/-! A single mark records the latest green score, the accumulated signed
change since then and their live sum. The read at k precedes cell k, whose
pulse occupies k < x ≤ k+1. Both readings use only past increments. -/
noncomputable section
namespace GreenRankCarry
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell
open SuperZetaResearch.LiuComparison DyadicPrimeWindow GreenWaveTransfer
open GreenLinkedTriangles GreenQuaternionMark GreenPreviousSigns
open scoped Classical

def Y (k : ℕ) := window discriminant23PrimeLogWeight (k:ℝ)
def increment (k : ℕ) :=
  strip k ((k:ℝ)+1) - strip ((k:ℝ)/2) (((k:ℝ)+1)/2)

theorem next_score (k : ℕ) : Y (k+1) = X k := by
  rw [Y,X,window_eq_cellSum _ (show (k:ℝ) < ((k+1:ℕ):ℝ) by push_cast; linarith) le_rfl]

theorem update (k : ℕ) : Y (k+1) = Y k + increment k := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have shell_eq (x : ℝ) (hx : 0 ≤ x) :
      window discriminant23PrimeLogWeight x = strip 0 x - strip 0 (x/2) := by
    rw [raw hx,GreenWaveTransfer.split (by linarith : (0:ℝ) ≤ x/2)
      (by linarith : x/2 ≤ x)]
    ring
  rw [Y,Y,Nat.cast_add,Nat.cast_one,shell_eq _ (by linarith),shell_eq _ hk,increment,
    GreenWaveTransfer.split hk (by linarith : (k:ℝ) ≤ k+1),
    GreenWaveTransfer.split (by linarith : (0:ℝ) ≤ k/2)
      (by linarith : (k:ℝ)/2 ≤ (k+1)/2)]
  ring

def last (P : PlaceChoices) : ℕ → ℕ
  | 0 => 0
  | k+1 => if greenStep P (k+1) then k+1 else last P k

theorem last_le (P : PlaceChoices) (k : ℕ) : last P k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [last]
    split <;> omega

theorem last_green (P : PlaceChoices) {p : ℕ} (hp : greenStep P p) :
    last P p = p := by
  cases p with
  | zero => rfl
  | succ k => rw [last,ite_eq_left hp]

theorem between (P : PlaceChoices) {p k : ℕ} (hp : greenStep P p) (hpk : p ≤ k)
    (clear : ∀ j, p < j → j ≤ k → ¬ greenStep P j) : last P k = p := by
  induction k, hpk using Nat.le_induction with
  | base => exact last_green P hp
  | succ k hk ih =>
    rw [last,ite_eq_right (clear _ (by omega) le_rfl)]
    exact ih fun j hj hj' => clear j hj (by omega)

def paint (P : PlaceChoices) : History
  | 0 => mark (ink (Y 0) 0 (Y 0))
  | k+1 =>
    let q := unmark (paint P k)
    let x := q.imI + q.imJ + increment k
    let b := if greenStep P (k+1) then x else q.imI
    mark (ink b (x-b) x)

theorem decode (P : PlaceChoices) (k : ℕ) :
    unmark (paint P k) = ink (Y (last P k)) (Y k - Y (last P k)) (Y k) := by
  induction k with
  | zero => rw [paint,recover,last,sub_self]
  | succ k ih =>
    rw [paint]
    simp only [ih,recover,ink,show ∀ a b : ℝ, a+(b-a) = b by intros;ring,← update]
    rw [last]
    split <;> rfl

/-- A second projection of the very same record. -/
def held (P : PlaceChoices) : History :=
  fun k => mark (ink (unmark (paint P k)).imJ (unmark (paint P k)).imK
    (unmark (paint P k)).imI)

theorem live_label (P : PlaceChoices) (k : ℕ) :
    label (paint P) k = if 0 ≤ Y k then 1 else -1 := by rw [label,decode]; rfl

theorem held_label (P : PlaceChoices) (k : ℕ) :
    label (held P) k = if 0 ≤ Y (last P k) then 1 else -1 := by
  rw [label,held,recover,decode]
  rfl

theorem no_switch (P : PlaceChoices) {k : ℕ} (h : ¬ greenStep P (k+1)) :
    label (held P) k = label (held P) (k+1) := by
  rw [held_label,held_label,last,ite_eq_right h]

theorem at_green (P : PlaceChoices) {p : ℕ} (hp : greenStep P p) :
    label (held P) p = label (paint P) p ∧
    unmark (paint P p) = ink (Y p) 0 (Y p) := by
  rw [held_label,live_label,decode,last_green P hp,sub_self]
  exact ⟨rfl,rfl⟩

theorem travel (P : PlaceChoices) {p q : ℕ} (hpq : p ≤ q) :
    (unmark (paint P q)).imK =
      (unmark (paint P p)).imK + ∑ k ∈ Ico p q, increment k := by
  rw [decode,decode]
  change Y q = Y p + _
  have d (k : ℕ) : increment k = Y (k+1) - Y k := by rw [update];ring
  simp only [d]
  rw [sum_Ico_eq_sub _ hpq,sum_range_sub,sum_range_sub]
  ring

theorem triangles (P : PlaceChoices) {p q : ℕ} (hp : greenStep P p) (hq : greenStep P q)
    (hpq : p ≤ q) :
    (unmark (paint P q)).imI =
      (unmark (paint P p)).imI + ∑ k ∈ Ico p q, increment k := by
  have e := travel P hpq
  rw [(at_green P hp).2,(at_green P hq).2] at *
  exact e

#print axioms next_score
#print axioms update
#print axioms last_le
#print axioms last_green
#print axioms between
#print axioms decode
#print axioms live_label
#print axioms held_label
#print axioms no_switch
#print axioms at_green
#print axioms travel
#print axioms triangles
end GreenRankCarry
