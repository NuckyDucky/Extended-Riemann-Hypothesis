import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Liu, Theorem 38.1, pp. 181–182, only (67) → (66).
Here b j stands for the negative block mass bⱼ⁻. No growth assumption is
needed for this averaging step. We use disjoint integer intervals with
geometric endpoints. All terms on the two sides of a cut are counted once.
-/
noncomputable section
namespace LiuBlocks
open Filter Finset Topology Asymptotics
open scoped ENNReal

def total (b : ℕ → ℝ) (R : ℝ) : ℝ := ∑ i ∈ range (⌊R⌋₊+1), (b i)^2

def block (b : ℕ → ℝ) (J L : ℕ) : ℝ := ∑ i ∈ Icc J L, (b i)^2

/-- The extended nonnegative liminf handles unbounded quotients, too.
Only cutoffs R > 1 matter in this limit. -/
def condition67 (b : ℕ → ℝ) :=
  liminf (fun R : ℝ => ENNReal.ofReal (total b R / Real.log R)) atTop = 0

def condition66 (b : ℕ → ℝ) :=
  ∃ J L : ℕ → ℕ, (∀ n, 0 < J n ∧ J n ≤ L n) ∧
    Tendsto J atTop atTop ∧
    Tendsto (fun n => (L n : ℝ) / (J n : ℝ)) atTop atTop ∧
    Tendsto (fun n => block b (J n) (L n)) atTop (𝓝 0)

variable {b : ℕ → ℝ}

theorem arbitrarily_small (h : condition67 b) {ε : ℝ} (he : 0 < ε) (A : ℝ) :
    ∃ R : ℝ, A ≤ R ∧ total b R / Real.log R < ε := by
  unfold condition67 at h
  have hf := (liminf_le_iff).mp h.le (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr he)
  obtain ⟨R,hR,hq⟩ := frequently_atTop.mp hf A
  exact ⟨R,hR,(ENNReal.ofReal_lt_ofReal_iff he).mp hq⟩

/-- Exactly Liu's little-o formulation along a sequence of real cutoffs. -/
theorem sequence_iff :
    condition67 b ↔ ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      (fun n => total b (R n)) =o[atTop] (fun n => Real.log (R n)) := by
  constructor
  · intro h
    have small (n : ℕ) := arbitrarily_small h
      (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity) ((n:ℝ)+2)
    choose R hR hq using small
    have hlog (n : ℕ) : 0 < Real.log (R n) := Real.log_pos (by linarith [hR n])
    refine ⟨R,tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ R n by linarith [hR n]))
      tendsto_natCast_atTop_atTop,?_⟩
    apply (isLittleO_iff_tendsto (fun n hn => ((hlog n).ne' hn).elim)).mpr
    apply squeeze_zero _ (fun n => (hq n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hlog n).le
  · rintro ⟨R,hR,ho⟩
    have hlog : ∀ᶠ n in atTop, Real.log (R n) = 0 → total b (R n) = 0 := by
      filter_upwards [hR.eventually (eventually_gt_atTop 1)] with n hn
      exact fun hz => ((Real.log_pos hn).ne' hz).elim
    have hq := ENNReal.tendsto_ofReal ((isLittleO_iff_tendsto' hlog).mp ho)
    rw [ENNReal.ofReal_zero] at hq
    unfold condition67
    apply le_antisymm _ bot_le
    apply (liminf_le_iff).mpr
    intro y hy
    exact hR.frequently (hq.eventually (gt_mem_nhds hy)).frequently

/-- If every closed block [J,pJ−1], J ≥ p, costs at least δ, then the
first n disjoint geometric blocks already cost at least nδ. -/
private theorem accumulated {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (h : ∀ J : ℕ, p ≤ J → δ ≤ block b J (J*p-1)) (n : ℕ) :
    (n:ℝ)*δ ≤ ∑ i ∈ range (p^(n+1)), (b i)^2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun i _ => sq_nonneg (b i)
  | succ n ih =>
    have hm : p^(n+1) ≤ p^(n+1)*p := Nat.le_mul_of_pos_right _ (by omega)
    have hpos : 1 ≤ p^(n+1)*p := by
      have hp' : 0 < p := by omega
      exact Nat.succ_le_of_lt (by positivity)
    have hi : Ico (p^(n+1)) (p^(n+1)*p) = Icc (p^(n+1)) (p^(n+1)*p-1) := by
      simpa only [Nat.sub_add_cancel hpos] using
        (Ico_add_one_right_eq_Icc (p^(n+1)) (p^(n+1)*p-1))
    rw [Nat.pow_succ p (n+1),← sum_range_add_sum_Ico _ hm,hi]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (h _ (Nat.le_self_pow (by omega) p))

/-- Quantitative obstruction to (67) obtained from a uniform block lower bound. -/
theorem geometric_lower {p : ℕ} (hp : 2 ≤ p) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ J : ℕ, p ≤ J → δ ≤ block b J (J*p-1))
    {R : ℝ} (hR : (p:ℝ)^2 ≤ R) :
    δ / (3 * Real.log p) ≤ total b R / Real.log R := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hr : 1 < R := by nlinarith
  have hl := Real.log_pos hp'
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hr.le hp'
  cases k with
  | zero => rw [pow_one] at hhi; nlinarith
  | succ n =>
    have hn : 1 ≤ n := by
      by_contra! hsmall
      have : n = 0 := by omega
      subst n
      exact (not_lt_of_ge hR) hhi
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hmass : (n:ℝ)*δ ≤ total b R := by
      have hfloor : p^(n+1) ≤ ⌊R⌋₊ := Nat.le_floor (by simpa only [Nat.cast_pow] using hlo)
      exact (accumulated hp h n).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.le_succ_of_le hfloor)) (fun _ _ _ => sq_nonneg _))
    have hlog : Real.log R ≤ (3*(n:ℝ)) * Real.log p := by
      have hlog' := Real.log_lt_log (by linarith : 0 < R) hhi
      rw [Real.log_pow] at hlog'
      apply hlog'.le.trans
      apply mul_le_mul_of_nonneg_right _ hl.le
      push_cast
      linarith
    apply (div_le_div_iff₀ (by positivity) (Real.log_pos hr)).mpr
    calc
      _ ≤ δ*((3*(n:ℝ))*Real.log p) := mul_le_mul_of_nonneg_left hlog hd.le
      _ = ((n:ℝ)*δ) * (3*Real.log p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)

theorem small_block (h : condition67 b) {p : ℕ} (hp : 2 ≤ p)
    {δ : ℝ} (hd : 0 < δ) : ∃ J : ℕ, p ≤ J ∧ block b J (J*p-1) < δ := by
  by_contra! hall
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨R,hR,hq⟩ := arbitrarily_small h
    (div_pos hd (mul_pos (by norm_num : (0:ℝ) < 3) (Real.log_pos hp'))) ((p:ℝ)^2)
  exact (not_lt_of_ge (geometric_lower hp hd hall hR)) hq

theorem windows (h : condition67 b) :
    ∃ J L : ℕ → ℕ, ∀ n, n+2 ≤ J n ∧ L n = J n*(n+2)-1 ∧
      J n ≤ L n ∧ (n:ℝ) ≤ (L n:ℝ)/(J n:ℝ) ∧
      block b (J n) (L n) < 1/((n:ℝ)+1) := by
  have hs (n : ℕ) := small_block h (p := n+2) (by omega)
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
  choose J hj hm using hs
  refine ⟨J,fun n => J n*(n+2)-1,fun n => ⟨hj n,rfl,?_,?_,hm n⟩⟩
  · have := hj n
    change J n ≤ J n*(n+2)-1
    rw [Nat.mul_add,Nat.mul_two]
    omega
  · have hp : 0 < J n := by have := hj n; omega
    apply (le_div_iff₀ (by positivity : (0:ℝ) < J n)).mpr
    exact_mod_cast (show n*J n ≤ J n*(n+2)-1 by
      rw [Nat.mul_comm n, Nat.mul_add,Nat.mul_two]; omega)

/-- The last implication on p. 181. No assertion about individual a_{p,k}. -/
theorem from_67 (h : condition67 b) : condition66 b := by
  obtain ⟨J,L,hw⟩ := windows h
  refine ⟨J,L,fun n => ⟨by have := (hw n).1; omega,(hw n).2.2.1⟩,?_,?_,?_⟩
  · exact tendsto_atTop_mono (fun n => show n ≤ J n by have := (hw n).1; omega) tendsto_id
  · exact tendsto_atTop_mono (fun n => (hw n).2.2.2.1) tendsto_natCast_atTop_atTop
  · exact squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun n => (hw n).2.2.2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem from_little_o {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hs : (fun n => total b (R n)) =o[atTop] (fun n => Real.log (R n))) :
    condition66 b := from_67 (sequence_iff.mpr ⟨R,hR,hs⟩)

end LiuBlocks
end

#print axioms LiuBlocks.sequence_iff
#print axioms LiuBlocks.geometric_lower
#print axioms LiuBlocks.windows
#print axioms LiuBlocks.from_67
#print axioms LiuBlocks.from_little_o
