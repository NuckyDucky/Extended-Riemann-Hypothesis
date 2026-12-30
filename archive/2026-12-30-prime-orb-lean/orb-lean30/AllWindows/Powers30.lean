import TurnFront
import Discriminant23CubicRootTrace
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter Finset OrbArithmetic.Sharp
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

-- Unmodified coefficient block from OrbCoefficients30.lean, lines 172–204.

/-- The nonnegative *prescribed* coefficients of Lemma 25.1. The identification
of their series with the logarithmic derivative is a separate assertion. -/
def presents (n : ℕ) (u : ℕ × ℕ) :=
  Nat.Prime u.1 ∧ 0 < u.2 ∧ n = u.1 ^ u.2

def localValue (p j : ℕ) : ℝ :=
  if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ j then 3 * log p else 0

def coeff (n : ℕ) : ℝ :=
  if h : ∃ u, presents n u then localValue h.choose.1 h.choose.2 else 0

theorem coeff_power {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    coeff (p^j) = localValue p j := by
  have h : ∃ u, presents (p^j) u := ⟨(p,j),hp,hj,rfl⟩
  rw [coeff,dite_eq_left h]
  obtain ⟨hr,hs,he⟩ := h.choose_spec
  obtain ⟨e,f⟩ := hp.pow_inj' hr hj.ne' hs.ne' he
  rw [← e,← f]

theorem coeff_off {n : ℕ} (h : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j) :
    coeff n = 0 := by
  refine dite_eq_right ?_
  exact fun ⟨u,hu⟩ => h ⟨u.1,u.2,hu⟩

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  · rename_i h
    have hp := log_pos (show 1 < (h.choose.1:ℝ) by exact_mod_cast h.choose_spec.1.one_lt)
    unfold localValue
    split <;> positivity
  · exact le_rfl
-- Start of the new §31 proof.
namespace SmallPowers
open FieldTarget SuperZetaResearch.Discriminant23SplitMass Polynomial
open private cubic cubic_monic from Discriminant23FactorialSplitMask
attribute [local instance 3000] instDecidableEqFin ZMod.decidableEq

theorem tag_of_no_root {p : ℕ} [NeZero p] (hp : p.Prime) (hne : p ≠ 23)
    (hn : ∀ x : ZMod p, x^3-x-1 ≠ 0) : Sextic.tag23 p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have r : discriminant23CubicRootCount p = 0 := by
    rw [discriminant23CubicRootCount, dite_eq_left hp]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have h := (Polynomial.mem_roots (cubic_monic (ZMod p)).ne_zero).mp (Multiset.mem_toFinset.mp hx)
    exact hn x (by simpa [Polynomial.IsRoot,cubic] using h)
  have h := discriminant23CubicRootCount_eq_split_indicators hp hne
  rw [r] at h
  unfold Sextic.tag23
  split_ifs at h ⊢ <;> first | rfl | omega

theorem tag2 : Sextic.tag23 2 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag3 : Sextic.tag23 3 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag13 : Sextic.tag23 13 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag29 : Sextic.tag23 29 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag31 : Sextic.tag23 31 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag41 : Sextic.tag23 41 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem tag47 : Sextic.tag23 47 = 2 :=
  tag_of_no_root (by decide) (by decide) (by decide)

theorem hit {p j : ℕ} (hp : p.Prime) (hne : p ≠ 23) (tag : Sextic.tag23 p = 2)
    (hj : 0 < j) (h3 : ¬3 ∣ j) : coeff (p^j) = 3 * log p := by
  rw [coeff_power hp hj, localValue, ite_eq_left ⟨hne,tag,h3⟩]

def sample : Finset ℕ := {2,4,16,32,3,9,13,29,31,41,47}

theorem picked :
    ∑ n ∈ sample, coeff n = 3 * log (2^4 * 3^2 * 13 * 29 * 31 * 41 * 47) := by
  have c2 : coeff 2 = 3 * log 2 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag2 (by decide) (by decide)
  have c4 : coeff 4 = 3 * log 2 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 2) (by decide) (by decide) tag2 (by decide) (by decide)
  have c16 : coeff 16 = 3 * log 2 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 4) (by decide) (by decide) tag2 (by decide) (by decide)
  have c32 : coeff 32 = 3 * log 2 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 5) (by decide) (by decide) tag2 (by decide) (by decide)
  have c3 : coeff 3 = 3 * log 3 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag3 (by decide) (by decide)
  have c9 : coeff 9 = 3 * log 3 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 2) (by decide) (by decide) tag3 (by decide) (by decide)
  have c13 : coeff 13 = 3 * log 13 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag13 (by decide) (by decide)
  have c29 : coeff 29 = 3 * log 29 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag29 (by decide) (by decide)
  have c31 : coeff 31 = 3 * log 31 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag31 (by decide) (by decide)
  have c41 : coeff 41 = 3 * log 41 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag41 (by decide) (by decide)
  have c47 : coeff 47 = 3 * log 47 := by
    simpa only [Nat.cast_ofNat] using! hit (j := 1) (by decide) (by decide) tag47 (by decide) (by decide)
  unfold sample
  simp only [sum_insert (by decide : (2:ℕ) ∉ ({4,16,32,3,9,13,29,31,41,47} : Finset ℕ))]
  simp [Finset.sum_insert,c2,c4,c16,c32,c3,c9,c13,c29,c31,c41,c47,Real.log_mul,Real.log_pow]
  ring

theorem log_bound :
    65.69 < (3:ℝ) * log (2^4 * 3^2 * 13 * 29 * 31 * 41 * 47) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^30 * 3 / (2^4 * 3^2 * 13 * 29 * 31 * 41 * 47) by norm_num)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9,Real.log_three_gt_d9]

theorem fortyseven : 65.69 < ∑ n ∈ Icc 1 47, coeff n := by
  have hs : sample ⊆ Icc 1 47 := by unfold sample; decide
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := coeff) hs (fun i _ _ => coeff_nonneg i)
  rw [picked] at h
  exact log_bound.trans_le h

theorem reflection_gap {b v : ℝ} (hb : -(15/2:ℝ) < b)
    (hv : Real.exp v < 48) :
    1 < Real.exp (-v/2) * (b + (∑ n ∈ Icc 1 47, coeff n) - Real.exp v + 1 - v) := by
  have hl : v < 4 := by
    have h := (Real.lt_log_iff_exp_lt (show (0:ℝ) < 48 by norm_num)).mpr hv
    rw [show (48:ℝ) = 2^4 * 3 by norm_num, Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have he : Real.exp (v/2) < 7 := by
    have h : Real.exp (v/2)^2 < 48 := by rw [sq,← Real.exp_add,add_halves]; exact hv
    nlinarith
  rw [neg_div, Real.exp_neg, inv_mul_eq_div, one_lt_div (Real.exp_pos _)]
  linarith [fortyseven]

#print axioms tag_of_no_root
#print axioms picked
#print axioms log_bound
#print axioms fortyseven
#print axioms reflection_gap
theorem no_tag_of_root {p : ℕ} [NeZero p] (hp : p.Prime) (hne : p ≠ 23)
    (x : ZMod p) (hx : x^3-x-1 = 0) : Sextic.tag23 p ≠ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have pos : 0 < discriminant23CubicRootCount p := by
    rw [discriminant23CubicRootCount,dite_eq_left hp]
    refine Finset.card_pos.mpr ⟨x, Multiset.mem_toFinset.mpr ?_⟩
    exact (Polynomial.mem_roots (cubic_monic (ZMod p)).ne_zero).mpr
      (by simpa [Polynomial.IsRoot,cubic] using hx)
  have h := discriminant23CubicRootCount_eq_split_indicators hp hne
  unfold Sextic.tag23
  split_ifs at h ⊢ <;> first | decide | omega

theorem complete : ∑ n ∈ Icc 1 47, coeff n =
    3 * log (2^4 * 3^2 * 13 * 29 * 31 * 41 * 47) := by
  rw [← picked]
  symm
  apply Finset.sum_subset (by unfold sample; decide)
  intro n hn hns
  have top := (Finset.mem_Icc.mp hn).2
  unfold coeff
  split
  · rename_i h
    obtain ⟨hp,hj,eq⟩ := h.choose_spec
    let p := h.choose.1
    let j := h.choose.2
    have lt : p^j ≤ 47 := eq ▸ top
    have hp' : p < 48 := by
      have : p^1 ≤ p^j := Nat.pow_le_pow_right hp.pos hj
      rw [pow_one] at this
      omega
    have hj' : j < 6 := by
      by_contra! h6
      have b : 2^6 ≤ p^j :=
        (Nat.pow_le_pow_left hp.two_le 6).trans (Nat.pow_le_pow_right hp.pos h6)
      omega
    change localValue p j = 0
    unfold localValue
    split
    · rename_i hit
      have tab : ∀ p : Fin 48, ∀ j : Fin 6, p.val.Prime → p.val ≠ 23 → 0 < j.val →
          ¬3 ∣ j.val → p.val^j.val ≤ 47 → p.val^j.val ∈ sample ∨
          p.val = 5 ∨ p.val = 7 ∨ p.val = 11 ∨ p.val = 17 ∨ p.val = 19 ∨ p.val = 37 ∨ p.val = 43 := by
        unfold sample
        decide
      have dis : p^j ∈ sample ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p = 37 ∨ p = 43 :=
        tab ⟨p,hp'⟩ ⟨j,hj'⟩ hp hit.1 hj hit.2.2 lt
      have tag := hit.2.1
      rcases dis with hx|h5|h7|h11|h17|h19|h37|h43
      · exact (hns (eq.symm ▸ hx)).elim
      · rw [h5] at tag
        exact (no_tag_of_root (by decide) (by decide) (2 : ZMod 5) (by decide) tag).elim
      · rw [h7] at tag
        exact (no_tag_of_root (by decide) (by decide) (5 : ZMod 7) (by decide) tag).elim
      · rw [h11] at tag
        exact (no_tag_of_root (by decide) (by decide) (6 : ZMod 11) (by decide) tag).elim
      · rw [h17] at tag
        exact (no_tag_of_root (by decide) (by decide) (5 : ZMod 17) (by decide) tag).elim
      · rw [h19] at tag
        exact (no_tag_of_root (by decide) (by decide) (6 : ZMod 19) (by decide) tag).elim
      · rw [h37] at tag
        exact (no_tag_of_root (by decide) (by decide) (13 : ZMod 37) (by decide) tag).elim
      · rw [h43] at tag
        exact (no_tag_of_root (by decide) (by decide) (10 : ZMod 43) (by decide) tag).elim
    · rfl
  · rfl

/-- Select an explicit interval in the prime-free open gap and
integrate there. The transform identity is required only on this gap. -/
theorem positive_witness (F : ℝ → ℝ) {b : ℝ} (hb : -(15/2:ℝ) < b)
    (reflection : ∀ t : ℝ, -log 48 < t → t + 1/250 < -log 47 →
      F t = ∫ w in (0:ℝ)..(1/250:ℝ), exp (-w/2) *
        (exp (-(-(t+w))/2)*(b + (∑ n ∈ Icc 1 47, coeff n) - exp (-(t+w)) + 1 - (-(t+w))) - 1)) :
    ∃ t : ℝ, 0 < F t := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < (47:ℝ)/48 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hl
  let t := -log 48 + 1/250
  have ht : -log 48 < t := by unfold t; linarith
  refine ⟨t, ?_⟩
  rw [reflection t ht (by unfold t; linarith)]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro w hw
    have hv : exp (-(t+w)) < 48 :=
      (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<48)).mp (by linarith [hw.1])
    exact mul_pos (exp_pos _) (sub_pos.mpr (reflection_gap hb hv))
  · norm_num

#print axioms no_tag_of_root
#print axioms complete
#print axioms positive_witness

end SmallPowers
end PrimeOrb.Continuous



