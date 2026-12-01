import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic

/-! Exact finite data for the displayed horn and a cyclotomic residue comparison. -/

namespace PrimeHorn

inductive Move where
  | fixed | swap | turn | reverseTurn | ramified
  deriving DecidableEq, Repr

def primesBelow (cutoff : ℕ) : List ℕ :=
  (List.range cutoff).filter fun p => decide p.Prime

def cubicRootCount (p : ℕ) : ℕ :=
  ((List.range p).filter fun x => (x ^ 3 + p - (x + 1)) % p == 0).length

-- These are consecutive power sums for t³ - t - 1, reduced modulo p.
def powerSums (p : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (3 % p, 0, 2 % p)
  | n + 1 =>
    let (a, b, c) := powerSums p n
    (b, c, (a + b) % p)

def leastDiscriminantRoot (p : ℕ) : ℕ :=
  ((List.range p).find? fun x => (x * x + 23) % p == 0).getD 0

def cubicMove (p : ℕ) : Move :=
  if p = 23 then .ramified
  else match cubicRootCount p with
    | 3 => .fixed
    | 0 =>
      let mark := ((powerSums p (2 * p + 1)).1 + p - (powerSums p (p + 2)).1) % p
      if mark = leastDiscriminantRoot p then .turn else .reverseTurn
    | _ => .swap

def Move.coefficient : Move → ℤ
  | .fixed => -2
  | .turn | .reverseTurn => 1
  | .swap | .ramified => 0

def Move.mapSlot : Move → Fin 3 → Fin 3
  | .turn, n => n + 1
  | .reverseTurn, n => n + 2
  | .swap, n => if n = 0 then 0 else if n = 1 then 2 else 1
  | .fixed, n | .ramified, n => n

def slotsBefore (x : ℕ) : List (Fin 3) :=
  (primesBelow x).foldl (fun slots p => slots.map (cubicMove p).mapSlot) [0, 1, 2]

def events (a b : ℕ) : List ℕ :=
  let selected := (primesBelow b).filter fun p => (cubicMove p).coefficient != 0
  (List.range b).filter fun x => a < x && selected.any (fun p => x == p || x == 2 * p)

def railCells (a b : ℕ) : List (ℕ × ℕ × ℕ) :=
  let marks := (primesBelow (b + 1)).filter fun p => a ≤ p
  let midpoints := List.zipWith (fun p q => (p + q) / 2) marks (marks.drop 1)
  let cuts := [a] ++ midpoints ++ [b]
  List.zipWith (fun p (left, right) => (p, left, right)) marks (cuts.zip (cuts.drop 1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem green_anchors_through_167 :
    (primesBelow 168).filter (fun p => cubicMove p == .fixed) = [59, 101, 167] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem selected_window_events : events 59 101 = [62, 71, 73, 82, 94] ∧
    events 101 167 = [118, 127, 131, 139, 142, 146, 151, 163] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- The entries are the slots reached by A, B and C, respectively. -/
theorem anchor_slots : slotsBefore 59 = [2, 0, 1] ∧
    slotsBefore 101 = [0, 1, 2] ∧ slotsBefore 167 = [1, 0, 2] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem six_slot_swaps :
    ([61, 67, 79, 83, 89, 97] : List ℕ).map cubicMove = List.replicate 6 .swap ∧
      slotsBefore 61 = [2, 0, 1] ∧ slotsBefore 83 = [0, 2, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- The coordinate of C in the slot list is 2. Each listed cell moves C off axis. -/
theorem c_swap_widths_59_to_101 :
    (((railCells 59 101).filter (fun (p, _, _) =>
      cubicMove p == .swap && ((slotsBefore p)[2]?).getD 0 != 0)).map
      (fun (_, left, right) => right - left)) = [4, 5, 5, 5, 7, 6] := by
  decide +kernel

/-- Translation by distinct residues is distinguishable already at the label `1`. -/
theorem residue_actions_ne_of_lt {m p q : ℕ} (hp : p < m) (hq : q < m) (hne : p ≠ q) :
    (fun t : ZMod m => (p : ZMod m) * t) ≠ (fun t : ZMod m => (q : ZMod m) * t) := by
  intro heq
  apply hne
  have at_one := congrArg ZMod.val (congrFun heq 1)
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using at_one

theorem two_swaps_have_distinct_residue_actions_mod_128 :
    ((61 : ZMod 128) * 1) ≠ ((83 : ZMod 128) * 1) := by
  decide +kernel

/-- A single short orbit can still visit three distinct marked residues. -/
theorem three_marked_hits_mod_128 :
    (31 : ZMod 128) * 1 = 31 ∧ (31 : ZMod 128) * 31 = 65 ∧
    (31 : ZMod 128) ^ 4 = 1 ∧ (1 : ZMod 128) ≠ 31 ∧
    (1 : ZMod 128) ≠ 65 ∧ (31 : ZMod 128) ≠ 65 := by
  decide +kernel

/-- Eliminate the step element from two visits to the same orbit. In an auxiliary
cyclic group, expressing the three labels as powers gives a weighted-average congruence. -/
theorem short_orbit_power_relation {G : Type*} [CommMonoid G]
    (label step : G) {i j : ℕ} (hij : i ≤ j) :
    (label * step ^ i) ^ j = label ^ (j - i) * (label * step ^ j) ^ i := by
  simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [Nat.mul_comm i j]

#print axioms green_anchors_through_167
#print axioms selected_window_events
#print axioms anchor_slots
#print axioms six_slot_swaps
#print axioms c_swap_widths_59_to_101
#print axioms residue_actions_ne_of_lt
#print axioms two_swaps_have_distinct_residue_actions_mod_128
#print axioms three_marked_hits_mod_128
#print axioms short_orbit_power_relation

end PrimeHorn
