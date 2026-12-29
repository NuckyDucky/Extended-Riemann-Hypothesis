import PrimeOrbFlowSquare29

/-!
# All reciprocal scales at one width

Put T = 2D(D+1). Reserve w/(D+1) list bits and at most w/T
bits for each of routing and the signed digits. The two extra
budgets cover every quotient scale simultaneously.
-/
namespace PrimeOrb.Square
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Filter

variable {D T J w H d k : ℕ}

/-- For large chunks use the exact remainder. Small chunks already fit. -/
theorem every (ht : 0 < T) (hw : T*T ≤ w) (hj : 0 < J) :
    w/J ≤ w/T ∨ w%(w/J)+1 ≤ w/T := by
  by_cases he : T ≤ J
  · exact Or.inl (Nat.div_le_div_left he ht)
  have h : J ≤ T := by omega
  have hjw := (Nat.mul_le_mul h h).trans hw
  have ht' : T ≤ w/T := (Nat.le_div_iff_mul_le ht).mpr hw
  right
  rw [Flow.remainder hj hjw]
  exact (Nat.mod_lt w hj).trans_le (h.trans ht')

theorem share (hD : 0 < D) (w : ℕ) :
    w/(D+1) + w/(D*(D+1)) ≤ w/D := by
  rw [Nat.le_div_iff_mul_le hD]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D+1 by omega)
  calc
    _ = (w/(D+1)*(D+1))*D + w/(D*(D+1))*(D*(D+1)) := by ring
    _ ≤ w*D + w := add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))
      (Nat.div_mul_le_self ..)
    _ = w*(D+1) := by ring

def reserve (D : ℕ) := D*(D+1)*2

theorem reserve_pos (hD : 0 < D) : 0 < reserve D := by
  unfold reserve
  positivity

theorem carry (hD : 0 < D) (w : ℕ) :
    w/(D+1) + w/reserve D + 8*(w/(reserve D*8)) ≤ w/D := by
  have hs := share hD w
  unfold reserve
  rw [← Nat.div_div_eq_div_mul w (D*(D+1)*2) 8,
      ← Nat.div_div_eq_div_mul w (D*(D+1)) 2]
  omega

theorem allocate (hD : 0 < D) (hd : d ≤ w/(D+1)) (hk : k ≤ w/reserve D)
    (scale : 2*w+1 ≤ 2^(w/(reserve D*8))) (height : H ≤ 2^(w/(reserve D*8))) :
    2^(d+k) * (2*H*w+1)^4 ≤ 2^(w/D) := by
  let t := w/(reserve D*8)
  have hh : 2*H*w+1 ≤ 2^(t+t) := calc
    _ ≤ 2*2^t*w+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 height)) 1
    _ ≤ 2^t*(2*w+1) := by
      rw [show 2*2^t*w = 2^t*(2*w) by ring,mul_add (2^t),mul_one]
      exact Nat.add_le_add_left (Nat.two_pow_pos _) _
    _ ≤ 2^t*2^t := Nat.mul_le_mul_left _ scale
    _ = _ := (pow_add ..).symm
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 4)).trans ?_
  rw [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h := carry hD w
  unfold t
  omega

theorem late (hD : 0 < D) : ∀ᶠ w : ℕ in atTop,
    reserve D * reserve D ≤ w ∧ 2*w+1 ≤ 2^(w/(reserve D*8)) :=
  (eventually_ge_atTop _).and
    (eventually_exp 2 1 _ (Nat.mul_pos (reserve_pos hD) (by decide)))

end PrimeOrb.Square
#print axioms PrimeOrb.Square.every
#print axioms PrimeOrb.Square.allocate
#print axioms PrimeOrb.Square.late
