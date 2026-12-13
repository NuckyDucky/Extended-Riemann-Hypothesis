import OrbitBinary
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed binary expansion in an integral basis

The coordinate estimates use OpenAI math's Primes/Digit/Coord, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. Each coordinate uses
one signed block of optimal length for the enclosing integer interval.
-/
noncomputable section
namespace FieldTarget.OrbitBits
open Module NumberField Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OrbitBinary

variable (K : Type) [Field K] [NumberField K]

abbrev Axis := Free.ChooseBasisIndex ℤ (𝓞 K)

def radius (B : ℕ) := ⌊exp (B + widthCoordCost K)⌋₊

abbrev Idx (B : ℕ) := Axis K × Slots (radius K B)

def c (B : ℕ) (i : Idx K B) : 𝓞 K :=
  coeff (radius K B) i.2 • (RingOfIntegers.basis K) i.1

def bit (B : ℕ) (i : Idx K B) (x : 𝓞 K) : 𝓞 K :=
  (OrbitBinary.bit (radius K B) ((RingOfIntegers.basis K).repr x i.1) i.2).val

theorem radius_pos (B : ℕ) : 0 < radius K B := by
  refine Nat.le_floor ?_
  rw [Nat.cast_one]
  exact one_le_exp (add_nonneg (Nat.cast_nonneg B) (widthCoordCost_pos K).le)

theorem binary (B : ℕ) (i : Idx K B) (x : 𝓞 K) :
    bit K B i x = 0 ∨ bit K B i x = 1 := by
  unfold bit
  generalize OrbitBinary.bit _ _ _ = a
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- The same coefficients work for all ring integers within the width budget. -/
theorem rep {B : ℕ} (x : 𝓞 K) (hx : WidthLE x B) :
    ∑ i, c K B i * bit K B i x = x := by
  let basis := RingOfIntegers.basis K
  have bound (i : Axis K) : |basis.repr x i| ≤ (radius K B : ℤ) := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    apply Nat.le_floor
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact hx.coord i
  refine Eq.trans ?_ (basis.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← decode _ (bound i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [c, bit, basis, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- Coefficient height is linear in the input height with a field-dependent offset. -/
theorem width (B : ℕ) (i : Idx K B) :
    WidthLE (c K B i) (B + 2*widthCoordCost K + log 2) := by
  rw [show (B:ℝ) + 2*widthCoordCost K + log 2 =
      (B + widthCoordCost K + log 2) + widthCoordCost K by ring]
  apply WidthLE.of_coord
  intro j
  rw [c, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split
  · rw [smul_eq_mul, mul_one, exp_add, exp_log (by norm_num)]
    have h₀ : |(coeff (radius K B) i.2 : ℝ)| ≤ 2 * radius K B := by
      exact_mod_cast coeff_le (radius_pos K B) i.2
    rw [mul_comm]
    exact h₀.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by norm_num))
  · simpa using (exp_pos ((B:ℝ) + widthCoordCost K + log 2)).le

theorem count (B : ℕ) : Fintype.card (Idx K B) =
    Fintype.card (Axis K) * (depth (radius K B) + 1) := by
  rw [Fintype.card_prod, OrbitBinary.count]

/-- Eventually at most two slots per unit of log width per coordinate. -/
theorem sizes :
    ∀ᶠ B : ℕ in atTop, Fintype.card (Idx K B) ≤ Fintype.card (Axis K) * (2*B) ∧
      Fintype.card (Idx K B) ≤ B^3 ∧ (B:ℝ) + 2*widthCoordCost K + log 2 ≤ (B:ℝ)^2 := by
  let C := widthCoordCost K
  have hlog : 0 < 2*log 2 - 1 := by linarith [log_two_gt_d9]
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [cast.eventually (eventually_gt_atTop ((C + log 2)/(2*log 2-1))),
    cast.eventually (eventually_ge_atTop (2*C + log 2)), eventually_ge_atTop 2,
    eventually_ge_atTop (2 * Fintype.card (Axis K))] with B hlim hc hb hr
  have hpow : (2:ℝ) * exp (B + C) < 2^(2*B) := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by norm_num) (exp_pos _).ne',
      log_exp, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [(div_lt_iff₀ hlog).mp hlim]
  have hsmall : 2 * radius K B < 2^(2*B) := by
    have h : (radius K B : ℝ) ≤ exp (B+C) := Nat.floor_le (exp_pos _).le
    exact_mod_cast (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_lt hpow
  have hlen : depth (radius K B) + 1 ≤ 2*B :=
    Nat.log_lt_of_lt_pow (by have := radius_pos K B; omega : 2 * radius K B ≠ 0) hsmall
  have hb' : 2 ≤ (B:ℝ) := by exact_mod_cast hb
  rw [count]
  have hcard := Nat.mul_le_mul_left (Fintype.card (Axis K)) hlen
  refine ⟨hcard, hcard.trans ?_, ?_⟩
  · calc
      _ = 2 * Fintype.card (Axis K) * B := by ring
      _ ≤ B * B := Nat.mul_le_mul_right B hr
      _ ≤ B^3 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  · change 2*widthCoordCost K + log 2 ≤ (B:ℝ) at hc
    linarith only [hc, mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg B)]

end FieldTarget.OrbitBits

#print axioms FieldTarget.OrbitBits.radius_pos
#print axioms FieldTarget.OrbitBits.binary
#print axioms FieldTarget.OrbitBits.rep
#print axioms FieldTarget.OrbitBits.width
#print axioms FieldTarget.OrbitBits.count
#print axioms FieldTarget.OrbitBits.sizes
