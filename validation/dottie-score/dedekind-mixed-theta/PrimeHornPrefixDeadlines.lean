import PrimeHornFrobenius
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace PrimeHorn.PrefixDeadline

def cycles (m : ℕ) := ((primesBelow (m+1)).filter fun p => p != 23 && cubicRootCount p == 0)
def differences (m : ℕ) : List ℤ :=
  let c := cycles m
  (c.flatMap fun p => c.map fun q => (p : ℤ)-q).eraseDups
def strip (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => let g := n.gcd mask; if g ≤ 1 then n else strip mask k (n/g)
def reading (m : ℕ) (y : ℤ) : ℕ :=
  let a := y^3-70*y-1
  let b := 3*y^2-24
  let n := (a^2+23*b^2).natAbs
  strip (m.factorial*b.natAbs) (n.log2+1) n

set_option maxRecDepth 8192 in
theorem third_rank_obstruction :
    cycles 31 = [2,3,13,29,31] ∧
    (((primesBelow 32).filter fun p => cubicRootCount p == 3).isEmpty = true) ∧
    (let ys := differences 31
     ys.all fun y => ys.all fun z => y == z ||
       [1,59].contains ((reading 31 y).gcd (reading 31 z))) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem seventh_rank_witnesses :
    let ps : List (ℤ × ℤ) := [(-45,-28),(-125,6),(-20,26),(-40,-10),(-108,1)]
    let ys := differences 151
    (ps.all fun (y,z) => ys.contains y && ys.contains z) = true ∧
    (ps.map fun (y,z) => (reading 151 y).gcd (reading 151 z)) = [167,173,211,223,307] := by
  decide +kernel

/-- A surviving norm cannot represent a rootless cubic, for either
orientation y. Conjugating the quaternion also preserves this norm. -/
theorem no_root_no_norm {K : Type*} [Field K] (y : K)
    (hnr : ∀ r : K, r^3-r-1 ≠ 0) (hb : 3*y^2-24 ≠ 0) :
    (y^3-70*y-1)^2+23*(3*y^2-24)^2 ≠ 0 := by
  intro hn
  let a := y^3-70*y-1
  let b := 3*y^2-24
  let s := -a/b
  have hb' : b ≠ 0 := hb
  have hn' : a^2+23*b^2=0 := hn
  have hs : s^2 = -23 := by
    change (-a/b)^2 = -23
    rw [div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 hb')]
    linear_combination hn'
  have hm : s*b = -a := div_mul_cancel₀ _ hb'
  apply hnr (y+s)
  calc
    _ = a+s*b+(3*y+s)*(s^2+23) := by dsimp [a,b]; ring
    _ = 0 := by rw [hm,hs]; ring

set_option maxRecDepth 8192 in
theorem seventh_rank_colors :
    ((primesBelow 152).filter fun p => cubicRootCount p == 3) = [59,101] ∧
    (cycles 151).length = 13 ∧
    ([167,173,211,223,307].all fun p => decide p.Prime && cubicRootCount p == 3) = true := by
  decide +kernel

end PrimeHorn.PrefixDeadline
#print axioms PrimeHorn.PrefixDeadline.third_rank_obstruction
#print axioms PrimeHorn.PrefixDeadline.seventh_rank_witnesses
#print axioms PrimeHorn.PrefixDeadline.no_root_no_norm
#print axioms PrimeHorn.PrefixDeadline.seventh_rank_colors
