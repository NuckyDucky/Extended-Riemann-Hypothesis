import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spacing of dyadic tests on a prescribed residue class

An elementary transfer of two linear bounds on the binary exponent
to any rational power strictly above their ratio. The starting point
is allowed to depend on that rational power, the divisor, and the
initial threshold. It is uniform in the choice of residue.
-/
namespace PrimeOrb.Spacing
open Filter

set_option maxHeartbeats 1300000

theorem expense {a b X k T J : ℕ}
    (ratio : 1015*b < 187*a)
    (late : 1015*b*4488 + 187*J*a ≤ X)
    (up : 187*T ≤ X + 4488) (bound : k ≤ 1015*T) :
    k*b + J*a ≤ X*a := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 187)
  calc
    _ ≤ 187 * (1015*T*b + J*a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b bound) _)
    _ = 1015*b*(187*T) + 187*J*a := by ring
    _ ≤ 1015*b*(X+4488) + 187*J*a := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _
    _ = 1015*b*X + (1015*b*4488 + 187*J*a) := by ring
    _ ≤ 1015*b*X + X := Nat.add_le_add_left late _
    _ = (1015*b+1)*X := by ring
    _ ≤ 187*a*X := Nat.mul_le_mul_right X ratio
    _ = _ := by ring

theorem power {a b X k Y J : ℕ} (hJ : 0 < J)
    (cost : k*b + J*a ≤ X*a) (floor : 2^X ≤ Y*J) :
    (2^k / J)^b ≤ Y^a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hJ (n := a))
  calc
    _ ≤ (2^k)^b * (2^J)^a := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(k*b+J*a) := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ 2^(X*a) := Nat.pow_le_pow_right (by decide) cost
    _ = (2^X)^a := pow_mul ..
    _ ≤ (Y*J)^a := Nat.pow_le_pow_left floor _
    _ = _ := mul_pow ..

def Frequent (P : ℕ → Prop) : Prop :=
  ∀ᶠ T in atTop, ∃ k, 187*T+1 ≤ k ∧ k ≤ 1015*T ∧ k % 12 = (1+7*T) % 12 ∧ P k

theorem transfer {P : ℕ → Prop} (hits : Frequent P) (J : ℕ) (hJ : 0 < J)
    (a b : ℕ) (ratio : 1015*b < 187*a) :
    ∀ᶠ Y : ℕ in atTop, ∀ c : ℕ, ∃ k, k % 12 = c % 12 ∧ P k ∧
      Y ≤ 2^k / J ∧ (2^k / J)^b ≤ Y^a := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hits
  let E := 1015*b*4488 + 187*J*a
  filter_upwards [eventually_ge_atTop (2^(187*m+E)), eventually_gt_atTop 0] with Y hY hy c
  let X := Nat.log 2 (Y*J)
  have hx : 187*m+E ≤ X :=
    Nat.le_log_of_pow_le (by decide) (hY.trans (Nat.le_mul_of_pos_right _ hJ))
  let T := 12*(X/2244+1) + (7*(c+11))%12
  have hT : X+1 ≤ 187*T := by unfold T; omega
  have up : 187*T ≤ X+4488 := by unfold T; omega
  obtain ⟨k,lo,hi,res,pk⟩ := hm T (by omega)
  have floor : 2^X ≤ Y*J := Nat.pow_log_le_self 2 (Nat.mul_pos hy hJ).ne'
  refine ⟨k,?_,pk,?_,power hJ (expense ratio (by change E ≤ X; omega) up hi) floor⟩
  · rw [res]
    unfold T
    omega
  · apply (Nat.le_div_iff_mul_le hJ).mpr
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y*J)).le.trans
      (Nat.pow_le_pow_right (by decide) ((show X+1 ≤ 187*T from hT).trans (by omega)))

end PrimeOrb.Spacing
#print axioms PrimeOrb.Spacing.expense
#print axioms PrimeOrb.Spacing.power
#print axioms PrimeOrb.Spacing.transfer
