module
public import OrbCharge

/-! ## The concrete cost of the two precision exponents
The lower bound on I and J comes from the same selected high banks.
The comparison of actual allowances is supplied in BudgetLabels.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Charge
open Real

theorem concrete {q : ℕ} (hq₀ : 1000000 ≤ q) {L M I J A B : ℝ}
    (hl : 0 ≤ L) (hi : 20000600 ≤ I) (hj : 20000600 ≤ J)
    (ha : 1000 * (q:ℝ)^2 ≤ A) (hb : 1000 * (q:ℝ)^2 ≤ B)
    (drop : 3 * log q + (2-1/A)*(2*I+log q) + (2-1/B)*(2*J+log q) ≤ M-L) :
    L + 7 * log q + 16000479999/100 < M ∧
    first q L + 700 + ⌊16000479999 / log q⌋₊ ≤ first q M := by
  have hq : 1 < q := by omega
  have hbase : 1000000 ≤ (q:ℝ) := by exact_mod_cast hq₀
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have lg := log_pos hq'
  have hs (D u : ℝ) (hd : 20000600 ≤ D) (hu : 1000 * (q:ℝ)^2 ≤ u) :
      16000479999/200 + 2*log q < (2-1/u)*(2*D+log q) := by
    have sq : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    have hu' : 1 < u := by linarith only [hq',hu,sq]
    have hp : 0 < u := zero_lt_one.trans hu'
    have big : 1000000 * (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith only [hbase]
    have frac : (40001200 + log q)/u < 1/200 :=
      (div_lt_iff₀ hp).mpr (by
        linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hq'),hu,sq,hq',hbase,big])
    have mul : 0 ≤ 2-1/u := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith only [hu']))
    calc
      _ < (2-1/u)*(40001200 + log q) := by
        rw [sub_mul,div_mul_eq_mul_div,one_mul]
        linarith only [frac]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd]) mul
  have diff : L + 7 * log q + 16000479999/100 < M := by
    linarith only [drop,hs I A hi ha,hs J B hj hb]
  refine ⟨diff,?_⟩
  let r := ⌊16000479999 / log q⌋₊
  have extra : (r:ℝ)*log q ≤ 16000479999 :=
    (le_div_iff₀ lg).mp (Nat.floor_le (by positivity))
  rw [Nat.add_assoc,← translate hq hl]
  apply monotone hq
  change L + (((700+r:ℕ):ℝ) * log q / 100) ≤ M
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
  linarith only [diff,extra]

#print axioms concrete
end PrimeOrb.Charge
