import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Orb30.Shell
noncomputable section
open Real Finset
set_option maxHeartbeats 900000

def pref (S : Finset ℕ) (b : ℕ → ℝ) (v : ℝ) :=
  exp (-v) * ∑ p ∈ S, if (p:ℝ) < exp v then b p else 0

def window (S : Finset ℕ) (b : ℕ → ℝ) (v : ℝ) :=
  exp (-v/2) * ∑ p ∈ S, if (p:ℝ) < exp v ∧ exp v ≤ 2*p then b p else 0

lemma recurrence (S : Finset ℕ) (b : ℕ → ℝ) (v : ℝ) :
    exp (-v/2) * window S b v = pref S b v - 1/2*pref S b (v-log 2) := by
  rw [window,← mul_assoc,← exp_add,show -v/2+ -v/2 = -v by ring]
  unfold pref
  rw [← mul_assoc (1/2:ℝ),neg_sub,exp_sub,exp_sub,exp_log (by norm_num),exp_neg]
  rw [show (1:ℝ)/2*(2/exp v)=(exp v)⁻¹ by ring,← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro q _
  by_cases h : (q:ℝ) < exp v / 2
  · simp [h,show (q:ℝ) < exp v by linarith [exp_pos v],show ¬ exp v ≤ 2*q by linarith]
  simp [h,show exp v ≤ 2*q by linarith]

def shift (v : ℝ) (i : ℕ) := v - i*log 2

lemma expansion (S : Finset ℕ) (b : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    pref S b v =
    (∑ j ∈ range n, (1/2:ℝ)^j * (exp (-(shift v j)/2) * window S b (shift v j))) +
      (1/2:ℝ)^n * pref S b (shift v n) := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [sum_range_succ,recurrence,pow_succ,
      show shift v (n+1) = shift v n - log 2 by simp [shift];ring]
    linear_combination ih

theorem reconstruct (S : Finset ℕ) (b : ℕ → ℝ) (d : ℝ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∃ n : ℕ, ∀ v ≤ d, pref S b v =
      ∑ j ∈ range n, (1/2:ℝ)^j * (exp (-(shift v j)/2) * window S b (shift v j)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d/log 2)
  have hl := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp hn
  refine ⟨n,?_⟩
  intro v hv
  have h : exp (shift v n) ≤ 1 := exp_le_one_iff.mpr (by unfold shift;linarith)
  have he : pref S b (shift v n) = 0 := by
    unfold pref
    rw [sum_eq_zero,mul_zero]
    intro p hp
    exact ite_eq_right (not_lt.mpr (h.trans (by exact_mod_cast (show 1 ≤ p by have := hS p hp;omega))))
  rw [expansion S b v n,he,mul_zero,add_zero]


/-- Coefficient of a fixed height after translating the prefix integrals. -/
def coeff (a d u : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, if a ≤ u+j*log 2 ∧ u+j*log 2 ≤ d then (1/2:ℝ)^j else 0

lemma coeff_step (a d u : ℝ) (n : ℕ) :
    coeff a d u (n+1) = (if a ≤ u ∧ u ≤ d then 1 else 0) + 1/2*coeff a d (u+log 2) n := by
  unfold coeff
  rw [sum_range_succ',add_comm,mul_sum]
  congr 1
  · simp
  apply sum_congr rfl
  intro j _
  rw [show u+((j+1:ℕ):ℝ)*log 2 = u+log 2+j*log 2 by push_cast;ring,pow_succ,mul_ite]
  split <;> ring

lemma coeff_bound (a d u : ℝ) (n : ℕ) :
    coeff a d u n ≤ 2 ∧ coeff a d u n ≤ 2*exp (u-a) := by
  induction n generalizing u with
  | zero => simpa only [coeff,range_zero,sum_empty] using (show (0:ℝ) ≤ 2 ∧ (0:ℝ) ≤ 2*exp (u-a) by constructor <;> positivity)
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (u+log 2)
    rw [show u+log 2-a = (u-a)+log 2 by ring,exp_add,exp_log (by norm_num)] at h2
    rw [coeff_step]
    split
    · rename_i e
      have ha : 1 ≤ exp (u-a) := one_le_exp_iff.mpr (sub_nonneg.mpr e.1)
      constructor <;> linarith
    constructor <;> linarith

theorem locality (a d u : ℝ) (n : ℕ) :
    coeff a d u n * exp (-u/2) ≤ 2 * exp (-a/2) * exp (-|u-a|/2) := by
  obtain ⟨h1,h2⟩ := coeff_bound a d u n
  rcases le_total a u with h|h
  · rw [mul_assoc 2,← exp_add,abs_of_nonneg (sub_nonneg.mpr h),
      show -a/2 + -(u-a)/2 = -u/2 by ring]
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos (-u/2)).le).trans_eq ?_
  rw [mul_assoc,mul_assoc 2 (exp (-a/2)),← exp_add,← exp_add,abs_of_nonpos (sub_nonpos.mpr h),
    show u-a + -u/2 = -a/2 + -(-(u-a))/2 by ring]

#print axioms locality

#print axioms reconstruct

open MeasureTheory
def value (v : ℝ) := (1-exp (-v))*exp (-v)
def density (v : ℝ) := (1-2*exp (-v))*exp (-v)

lemma primitive (a d : ℝ) (hd : a ≤ d) :
    (∫ v in Set.Ioc a d, density v) = value a - value d := by
  rw [← intervalIntegral.integral_of_le hd]
  have h (x : ℝ) : HasDerivAt (fun t => -value t) (density x) x := by
    have he := (hasDerivAt_id' x).neg.exp
    convert ((hasDerivAt_const x (1:ℝ) |>.sub he).mul he).neg using 1
    all_goals first | rfl | (simp only [density,Pi.neg_apply,Pi.sub_apply];ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -value t) (f':=density) (fun x _ => h x)
    ((show Continuous density by unfold density;fun_prop).intervalIntegrable a d)]
  ring

def atom (p : ℕ) (b : ℝ) (v : ℝ) := (Set.Ioi (log (p:ℝ))).indicator
  (fun u => b * density u) v

lemma atom_sum {a d : ℝ} (hd : a ≤ d) (p : ℕ) (b : ℝ) :
    (if a ≤ log p ∧ log p < d then b * value (log p) else 0) =
      (if log p < d then b * value d else 0) -
      (if log p < a then b * value a else 0) +
      ∫ v in Set.Ioc a d, atom p b v := by
  unfold atom
  rw [setIntegral_indicator measurableSet_Ioi,Set.Ioc_inter_Ioi,integral_const_mul]
  by_cases h : log (p:ℝ) < a
  · rw [max_eq_left h.le,primitive _ _ hd,ite_eq_right (fun e => h.not_ge e.1),
      ite_eq_left (h.trans_le hd),ite_eq_left h]
    ring
  rw [max_eq_right (le_of_not_gt h),ite_eq_right h]
  by_cases e : log (p:ℝ) < d
  · rw [primitive _ _ e.le,ite_eq_left ⟨le_of_not_gt h,e⟩,ite_eq_left e]
    ring
  rw [Set.Ioc_eq_empty_of_le (le_of_not_gt e),setIntegral_empty,ite_eq_right (fun z => e z.2),ite_eq_right e]
  ring

lemma value_eq {p : ℕ} (hp : 0 < p) :
    value (log p) = 1/(p:ℝ)-1/(p:ℝ)^2 := by
  rw [value,exp_neg,exp_log (by positivity)]
  ring

theorem partial_sum {a d : ℝ} (hd : a ≤ d) (S : Finset ℕ) (b : ℕ → ℝ)
    (hS : ∀ p ∈ S, 0 < p) :
    (∑ p ∈ S, if a ≤ log p ∧ log p < d then b p * (1/(p:ℝ)-1/(p:ℝ)^2) else 0) =
    (1-exp (-d))*pref S b d - (1-exp (-a))*pref S b a +
      ∫ v in Set.Ioc a d, (1-2*exp (-v))*pref S b v := by
  have hi (p : ℕ) (_ : p ∈ S) : IntegrableOn (atom p (b p)) (Set.Ioc a d) := by
    apply IntegrableOn.indicator _ measurableSet_Ioi
    apply Continuous.integrableOn_Ioc
    unfold density
    fun_prop
  have he (v : ℝ) : (1-2*exp (-v))*pref S b v = ∑ p ∈ S, atom p (b p) v := by
    rw [pref,← mul_assoc,mul_sum]
    apply sum_congr rfl
    intro p hp
    simp only [← log_lt_iff_lt_exp (by exact_mod_cast hS p hp : 0 < (p:ℝ))]
    by_cases h : log (p:ℝ) < v
    · simp [atom,h,density];ring
    simp [atom,h]
  simp_rw [he]
  rw [integral_finsetSum S hi,pref,pref,← mul_assoc,← mul_assoc (1-exp (-a)),
    mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hS p hp
  simp only [← log_lt_iff_lt_exp h0]
  rw [← value_eq (hS p hp),atom_sum hd]
  simp only [mul_ite,mul_zero,value,mul_comm (b p)]

#print axioms partial_sum


/-- Signed endpoint counts. At most one component enters a test interval
without leaving, and at most one leaves without entering. -/
theorem crossed {ι : Type*} (S : Finset ι) (l r : ι → ℝ)
    (ord : ∀ i ∈ S, l i ≤ r i)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (a b : ℝ) :
    |(∑ i ∈ S, ((if r i ∈ Set.Icc a b then 1 else 0 : ℤ) -
      (if l i ∈ Set.Icc a b then 1 else 0)))| ≤ 1 := by
  classical
  let U := S.filter fun i => r i ∈ Set.Icc a b ∧ l i ∉ Set.Icc a b
  let V := S.filter fun i => l i ∈ Set.Icc a b ∧ r i ∉ Set.Icc a b
  have u (i : ι) (h : i ∈ U) : i ∈ S ∧ l i < a ∧ a ≤ r i := by
    obtain ⟨hi,⟨ha,hb⟩,hn⟩ := mem_filter.mp h
    exact ⟨hi,lt_of_not_ge (fun h' => hn ⟨h',(ord i hi).trans hb⟩),ha⟩
  have v (i : ι) (h : i ∈ V) : i ∈ S ∧ l i ≤ b ∧ b < r i := by
    obtain ⟨hi,⟨ha,hb⟩,hn⟩ := mem_filter.mp h
    exact ⟨hi,hb,lt_of_not_ge (fun h' => hn ⟨ha.trans (ord i hi),h'⟩)⟩
  have hu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    obtain ⟨hi,h1,h2⟩ := u _ hi
    obtain ⟨hj,h3,h4⟩ := u _ hj
    rcases sep i hi j hj h with h|h <;> linarith
  have hv : V.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    obtain ⟨hi,h1,h2⟩ := v _ hi
    obtain ⟨hj,h3,h4⟩ := v _ hj
    rcases sep i hi j hj h with h|h <;> linarith
  have e : (∑ i ∈ S, ((if r i ∈ Set.Icc a b then 1 else 0 : ℤ) -
      (if l i ∈ Set.Icc a b then 1 else 0))) = (U.card:ℤ)-V.card := by
    rw [show (U.card:ℤ) = ∑ _ ∈ U, (1:ℤ) by simp,show (V.card:ℤ) = ∑ _ ∈ V, (1:ℤ) by simp]
    unfold U V
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : r i ∈ Set.Icc a b <;> by_cases k : l i ∈ Set.Icc a b <;> simp [h,k]
  rw [e,abs_le]
  omega

#print axioms crossed


/-- Both the raw trace and its exponentially weighted version are
integrable, for arbitrary signed coefficients. -/
lemma window_integrable (S : Finset ℕ) (b : ℕ → ℝ) (hS : ∀ p ∈ S, 2 ≤ p)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun v => g v * window S b v) := by
  let F (p : ℕ) := (Set.Ioc (log (p:ℝ)) (log (2*p:ℝ))).indicator
    (fun v => g v * exp (-v/2) * b p)
  have e : (fun v => g v * window S b v) = fun v => ∑ p ∈ S, F p v := by
    funext v
    rw [window,← mul_assoc,mul_sum]
    apply sum_congr rfl
    intro p hp
    have h0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by have := hS p hp; omega)
    simp only [← log_lt_iff_lt_exp h0,← le_log_iff_exp_le (by positivity : 0 < (2*p:ℝ))]
    unfold F
    by_cases h : log (p:ℝ) < v ∧ v ≤ log (2*p:ℝ)
    · rw [ite_eq_left h,Set.indicator_of_mem (show v ∈ Set.Ioc (log (p:ℝ)) (log (2*p:ℝ)) from h)]
    rw [ite_eq_right h,Set.indicator_of_notMem (show v ∉ Set.Ioc (log (p:ℝ)) (log (2*p:ℝ)) from h),mul_zero]
  rw [e]
  apply integrable_finsetSum
  intro p _
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply Continuous.integrableOn_Ioc
  fun_prop

lemma below (S : Finset ℕ) (b : ℕ → ℝ) (hS : ∀ p ∈ S, 2 ≤ p)
    {u : ℝ} (hu : u ≤ log 2) : window S b u = 0 := by
  have he := (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp hu
  rw [window,sum_eq_zero,mul_zero]
  intro p hp
  exact ite_eq_right (fun h => h.1.not_ge (he.trans (by exact_mod_cast hS p hp)))

/-- Coefficient identity including translation back to the original height. -/
def part (a d : ℝ) (g : ℝ → ℝ) (j : ℕ) (u : ℝ) :=
  if a ≤ u+j*log 2 ∧ u+j*log 2 ≤ d then (1/2:ℝ)^j*g u else 0

lemma part_int (a d : ℝ) (g : ℝ → ℝ) (hg : Integrable g) (j : ℕ) :
    Integrable (part a d g j) := by
  have hm : MeasurableSet {u : ℝ | a ≤ u+j*log 2 ∧ u+j*log 2 ≤ d} :=
    (show Continuous (fun u : ℝ => u+j*log 2) by fun_prop).measurable measurableSet_Icc
  have e : part a d g j = ({u : ℝ | a ≤ u+j*log 2 ∧ u+j*log 2 ≤ d} : Set ℝ).indicator
      (fun u => (1/2:ℝ)^j * g u) := by
    funext u
    by_cases h : a ≤ u+j*log 2 ∧ u+j*log 2 ≤ d <;> simp [part,h]
  rw [e]
  exact (hg.const_mul ((1/2:ℝ)^j)).indicator hm

lemma translate (a d : ℝ) (g : ℝ → ℝ) (hg : Integrable g) (n : ℕ) :
    (∫ v, ∑ j ∈ range n, part a d g j (shift v j)) = ∫ u, coeff a d u n * g u := by
  have he (u : ℝ) : coeff a d u n * g u = ∑ j ∈ range n, part a d g j u := by
    simp only [coeff,sum_mul,part,ite_mul,zero_mul]
  simp_rw [he]
  unfold shift
  rw [integral_finsetSum _ (fun j _ => (part_int a d g hg j).comp_sub_right (j*log 2)),
    integral_finsetSum _ (fun j _ => part_int a d g hg j)]
  exact sum_congr rfl fun j _ => integral_sub_right_eq_self (part a d g j) ((j:ℝ)*log 2)

/-- The local integral estimate for either sign, by replacing b with -b.
No sorting, spacing, or positivity of the b's is needed. -/
theorem local_bound (S : Finset ℕ) (b : ℕ → ℝ) (hS : ∀ p ∈ S, 2 ≤ p) (a d : ℝ) :
    (∫ v in Set.Icc a d, max (pref S b v) 0) ≤
    2*exp (-a/2) * ∫ u in Set.Ioc (log 2) d, max (window S b u) 0 := by
  obtain ⟨n,he⟩ := reconstruct S b d hS
  let g (u : ℝ) := exp (-u/2) * max (window S b u) 0
  have hg : Integrable g := by
    have h := (window_integrable S b hS (g:=fun u => exp (-u/2)) (by fun_prop)).pos_part
    have eq (u : ℝ) : g u = max (exp (-u/2) * window S b u) 0 := by
      unfold g
      rw [mul_max_of_nonneg _ _ (exp_pos _).le,mul_zero]
    rw [show g = _ from funext eq]
    exact h
  have hw : Integrable (window S b) := by
    simpa using window_integrable S b hS (g:=fun _ => 1) continuous_const
  let T (v : ℝ) := ∑ j ∈ range n, part a d g j (shift v j)
  have ht : Integrable T := integrable_finsetSum _ (fun j _ =>
    (part_int a d g hg j).comp_sub_right (j*log 2))
  have pos (u : ℝ) : 0 ≤ g u := mul_nonneg (exp_pos _).le (le_max_right _ _)
  have bound (v : ℝ) :
      (Set.Icc a d).indicator (fun u => max (pref S b u) 0) v ≤ T v := by
    have hn : 0 ≤ T v := by
      apply sum_nonneg
      intro j _
      unfold part
      split
      · exact mul_nonneg (by positivity) (pos _)
      exact le_rfl
    by_cases hv : v ∈ Set.Icc a d
    · rw [Set.indicator_of_mem hv,he v hv.2]
      apply max_le _ hn
      apply sum_le_sum
      intro j _
      rw [part,show shift v j+j*log 2 = v by unfold shift;ring,ite_eq_left (show a ≤ v ∧ v ≤ d from hv)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le) (by positivity)
    rwa [Set.indicator_of_notMem hv]
  rw [← integral_indicator measurableSet_Icc]
  have hnn (v : ℝ) : 0 ≤ (Set.Icc a d).indicator (fun u => max (pref S b u) 0) v := by
    by_cases h : v ∈ Set.Icc a d
    · rw [Set.indicator_of_mem h]; exact le_max_right _ _
    rw [Set.indicator_of_notMem h]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) ht
    (Filter.Eventually.of_forall bound)).trans ?_
  unfold T
  rw [translate a d g hg,← integral_const_mul,← integral_indicator measurableSet_Ioc]
  have hfinal := (hw.pos_part.const_mul (2*exp (-a/2))).indicator
    (show MeasurableSet (Set.Ioc (log 2) d) from measurableSet_Ioc)
  have hn (u : ℝ) : 0 ≤ coeff a d u n := by
    unfold coeff
    apply sum_nonneg
    intro i _
    split <;> positivity
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => mul_nonneg (hn u) (pos u))) hfinal
  filter_upwards with u
  by_cases h : u ∈ Set.Ioc (log 2) d
  · rw [Set.indicator_of_mem h]
    have h1 := locality a d u n
    have h2 : exp (-|u-a|/2) ≤ 1 := exp_le_one_iff.mpr (by linarith [abs_nonneg (u-a)])
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_of_le_one_right (by positivity) h2)) (le_max_right _ _)
  rw [Set.indicator_of_notMem h]
  by_cases hu : u ≤ log 2
  · simp [g,below S b hS hu]
  have hd : d < u := lt_of_not_ge (fun e => h ⟨lt_of_not_ge hu,e⟩)
  have hc : coeff a d u n = 0 := by
    unfold coeff
    apply sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => hd.not_ge ((le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg i) (log_nonneg (by norm_num)))).trans h.2))
  rw [hc,zero_mul]

#print axioms local_bound

end
end Orb30.Shell


namespace Orb30.Moving
/-- No primality condition on the digit base. The inflated window does not
change the integer selection even at the top of the allowed t interval. -/
theorem same_primes {U V p : ℕ} (hp : Nat.Prime p) (_hu : ¬ Nat.Prime U)
    (hv : ¬ Nat.Prime V) (hV : 0 < V) {t : ℝ}
    (ht : 1 ≤ t) (he : t ≤ 1+1/(4*V:ℝ)) :
    ((U:ℝ) ≤ t*p ∧ t*p ≤ V) ↔ U ≤ p ∧ p < V := by
  have h0 : 0 < (V:ℝ) := by exact_mod_cast hV
  have h1 : (p:ℝ) ≤ t*p := le_mul_of_one_le_left (by positivity) ht
  have ht' : (t-1)*(V:ℝ) ≤ 1/4 := by
    have h2 : t-1 ≤ 1/(4*V:ℝ) := by linarith
    have h3 := (le_div_iff₀ (by positivity : 0 < (4*V:ℝ))).mp h2
    linarith
  have hgap (h : p ≤ V) : t*p ≤ (p:ℝ)+1/4 := by
    have h2 : (p:ℝ) ≤ V := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht)]
  have hV' : p ≠ V := fun h => hv (h ▸ hp)
  constructor
  · rintro ⟨h,k⟩
    have hl : p ≤ V := by exact_mod_cast h1.trans k
    refine ⟨?_,lt_of_le_of_ne hl hV'⟩
    by_contra! l
    have hs : (p:ℝ)+1 ≤ U := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [hgap hl]
  rintro ⟨h,k⟩
  have hL : (U:ℝ) ≤ p := by exact_mod_cast h
  have hR : (p:ℝ)+1 ≤ V := by exact_mod_cast Nat.succ_le_of_lt k
  exact ⟨hL.trans h1,by linarith [hgap k.le]⟩

theorem ratio_gap {n m V : ℕ} (hn : 0 < n) (h : n < m) (hm : n ≤ V) :
    1 + 1/(V:ℝ) ≤ m/(n:ℝ) := by
  have h1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : (n:ℝ) ≤ V := by exact_mod_cast hm
  have h3 : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
  refine le_trans (add_le_add (le_refl 1) (one_div_le_one_div_of_le h1 h2)) ?_
  rw [show (1:ℝ) + 1/n = ((n:ℝ)+1)/n by rw [add_div,div_self h1.ne']]
  exact div_le_div_of_nonneg_right h3 h1.le

#print axioms same_primes
#print axioms ratio_gap
end Orb30.Moving

