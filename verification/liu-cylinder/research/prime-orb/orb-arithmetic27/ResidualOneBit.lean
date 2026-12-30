import ResidualTight

/-! ## One arithmetic example puts the rounding loss within one total bit

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}
variable {N : ℕ} {ρ L B : ℝ}

def slack (N : ℕ) : ℝ := 1 + 1 / N

lemma slack_pos (hN : 0 < N) : 1 < slack N := by
  unfold slack
  exact lt_add_of_pos_right _ (by positivity)

lemma slack_two (hN : 0 < N) : slack N ≤ 2 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold slack
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h]

theorem round_all (hm : 0 < M) (hN : 0 < N) (hk : k ≤ N) :
    slack N * units M k ≤ 2 * loadAt k M := by
  by_cases hz : k = 0
  · have he := (units_iff (k:=k) (j:=0) hm).mpr (by omega)
    rw [Nat.eq_zero_of_le_zero he,hz]
    simp [loadAt]
  rcases le_or_gt k M with h|h
  · rw [units_small hm (Nat.pos_of_ne_zero hz) h,loadAt,min_eq_left h,
      div_self (Nat.cast_ne_zero.mpr hz),Nat.cast_one,mul_one,mul_one]
    exact slack_two hN
  have lim : slack N * M ≤ (M:ℝ) + 1 := by
    have mn : (M:ℝ) ≤ N := by exact_mod_cast h.le.trans hk
    rw [slack,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add le_rfl ((div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr (by simpa using mn))
  have hh : slack N * (2*M/(M+1) : ℝ) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linear_combination 2 * lim
  have pp : 0 < slack N := lt_trans zero_lt_one (slack_pos hN)
  refine (mul_le_mul_of_nonneg_left (units_ratio hm k) pp.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by unfold loadAt; positivity)

variable [Fintype S] [Nonempty S] [Fintype I]

lemma width_all (hm : 0 < M) (cap : Nat.card S ≤ N) (u : S → I) (f : S → T) :
    slack N * width u f M ≤ 2 * fractional u f M := by
  rw [width,Nat.cast_sum,fractional,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine round_all hm (Nat.card_pos.trans_le cap) (le_trans ?_ cap)
  obtain ⟨t,ht⟩ := top_cell u f i
  rw [ht]
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=fun s => s ∈ cell u f i t))

theorem Plan.one_bit [Fintype E] {U : View Plane E} {z : E → S}
    (p : Plan z (key U) u f M) (hm : 0 < M) (hn : 0 < n)
    (cap : Nat.card S ≤ N)
    (cov : Fractional (block (key U) z) (slack N * factor n (L+B))) :
    bill n (width u f M) ≤ L + B + log 2 / n / 100 := by
  have pos := lt_trans zero_lt_one (slack_pos (Nat.card_pos.trans_le cap))
  refine to_price (width_pos u f hm) hn (by norm_num) ?_
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ _ := width_all hm cap u f
    _ ≤ 2 * (slack N * factor n (L+B)) := mul_le_mul_of_nonneg_left
          (p.bound hm (mul_pos pos (factor_pos ..)).le cov) (by norm_num)
    _ = _ := by ring

#print axioms slack_pos
#print axioms slack_two
#print axioms round_all
#print axioms width_all
#print axioms Plan.one_bit
end OrbArithmetic.Residual
