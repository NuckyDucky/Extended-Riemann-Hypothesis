import RayChoose
import RayKernel

/-! ## A square root lower bound for the total smoothed prime weight -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

def pooled (K : Type) [Field K] [NumberField K] (p : Prime) : ℝ :=
  ∑ g : Gal(K/ℚ), ordinary g p

def parityScore (w : Weight) (x : ℝ) :=
  ∑ p ∈ upTo x, w p * parity (x-loc p)

variable (K : Type) [Field K] [NumberField K]
lemma pooled_nonneg (p : Prime) : 0 ≤ pooled K p :=
  sum_nonneg fun g _ => ordinary_nonneg g p

variable [IsGalois ℚ K]
lemma pooled_exact :
    ∀ᶠ x : ℝ in atTop, ∀ p : Prime, x/2 < loc p → pooled K p = loc p/p.val := by
  let bad := {p : Prime | ∑ g : Gal(K/ℚ), primeWeight g p ≠ dLog p}
  have hf : bad.Finite := eventually_cofinite.mp (FieldTarget.AxisLayer.total K)
  obtain ⟨L,cap⟩ := (hf.image loc).bddAbove
  filter_upwards [eventually_ge_atTop (2*L)] with x hx p hp
  have e : ∑ g : Gal(K/ℚ), primeWeight g p = dLog p := by
    by_contra ne
    have a : loc p ≤ L := cap (Set.mem_image_of_mem loc (show p ∈ bad from ne))
    linarith only [hx,hp,a]
  simp only [primeWeight,← sum_mul] at e
  have b : (∑ g : Gal(K/ℚ), mass g p) = 1 := mul_right_cancel₀
    (dLog_pos p).ne' (e.trans (one_mul _).symm)
  rw [pooled]
  simp only [ordinary,← sum_mul,b,one_mul,loc]

omit [IsGalois ℚ K] in
lemma parity_log {x : ℝ} (p : Prime) (e : pooled K p = loc p/p.val) :
    exp x*(pooled K p*parity (x-loc p)) = ((⌊exp x⌋₊/p.val%2:ℕ):ℝ)*loc p := by
  have hp := ppos p
  rw [parity,exp_sub,show exp (loc p) = (p.val:ℝ) from exp_log hp,
    Nat.floor_div_natCast,e]
  field_simp

omit [IsGalois ℚ K] in
lemma middle_compare {x : ℝ} (hx : 1 ≤ x)
    (unram : ∀ p : Prime, x/2 < loc p → pooled K p = loc p/p.val) :
    log (middle ⌊exp x⌋₊) ≤ (floorScale x+1)*x + exp x * parityScore (pooled K) x := by
  have h0 : 0 ≤ x := by linarith
  have hn : 0 < ⌊exp x⌋₊ := Nat.floor_pos.mpr (one_le_exp h0)
  have each (p : Prime) : valuation ⌊exp x⌋₊ p ≤
      (if p ∈ upTo (x/2) then x else 0) + exp x * (pooled K p*parity (x-loc p)) := by
    split
    · have a := log_le_log (by exact_mod_cast hn : 0 < (⌊exp x⌋₊:ℝ))
        (Nat.floor_le (exp_pos x).le)
      rw [log_exp] at a
      exact ((valuation_le hn p).trans a).trans (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (mul_nonneg (pooled_nonneg K p) (parity_nonneg _))))
    next h =>
      have hp : x/2 < loc p := lt_of_not_ge (fun a => h (mem_upTo.mpr a))
      have big : ⌊exp x⌋₊ < p.val^2 := by
        have a : floorScale x < p.val := (lt_log_iff_exp_lt (ppos p)).mp hp
        have l : exp x < (p.val:ℝ)^2 := by
          rw [← scale_sq]; exact pow_lt_pow_left₀ a (scale_pos x).le (by norm_num)
        exact_mod_cast (Nat.floor_le (exp_pos x).le).trans_lt l
      rw [zero_add,parity_log K p (unram p hp)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast valuation_parity hn p big) (loc_pos p).le
  rw [← middle_sum]
  refine (sum_le_sum (s := upTo x) fun p _ => each p).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ h0) le_rfl
  let d := (upTo x).filter (fun p => p ∈ upTo (x/2))
  have sub : d ⊆ segment 0 (x/2) := fun p hp => mem_segment.mpr
    ⟨(loc_pos p).le,mem_upTo.mp (mem_filter.mp hp).2⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (segment_count _ _)

theorem parity_lower :
    ∀ᶠ x : ℝ in atTop, log 2 - 6*x / floorScale x ≤ parityScore (pooled K) x := by
  filter_upwards [pooled_exact K,eventually_ge_atTop 1] with x good hx
  have h0 : 0 ≤ x := zero_le_one.trans hx
  have b := middle_compare K hx good
  have c := middle_lower ⌊exp x⌋₊
  have l : log ((⌊exp x⌋₊:ℝ)+1) ≤ log 2+x := by
    rw [show log 2 + x = log (2*exp x) by rw [log_mul (by norm_num) (exp_pos x).ne',log_exp]]
    apply log_le_log (by positivity)
    linarith only [Nat.floor_le (exp_pos x).le,one_le_exp h0]
  have d := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (exp x)).le (log_pos
    (by norm_num : (1:ℝ) < 2)).le
  have u : log 2 ≤ 1 := log_le_sub_one_of_pos (by norm_num) |>.trans (by norm_num)
  have fs : 1 ≤ floorScale x := one_le_exp (by positivity)
  have cost : exp x*(6*x / floorScale x) = 6*x*floorScale x := by
    have := scale_pos x
    rw [← scale_sq];field_simp
  apply le_of_mul_le_mul_left _ (exp_pos x)
  rw [mul_sub,cost]
  linarith only [b,c,l,d,u,hx,le_mul_of_one_le_right h0 fs]

#print axioms pooled_exact
#print axioms middle_compare
#print axioms parity_lower
end OrbArithmetic.Sharp
