import TurnOrder
import OrderedPairs

namespace CylinderBand.Order
open PrimeHorn Real MeasureTheory Set
open scoped Classical
noncomputable section

/-- Two cuts at each ordinate preserve endpoint visits exactly. -/
def cut (S : Finset ℕ) (closed : Bool) (x : ℝ) :=
  S.filter fun p : ℕ => if closed then log p ≤ x else log p < x

def state (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) (closed : Bool) (x : ℝ) (i : Label) :=
  (∑ p ∈ cut (sample N) closed x, classWeight P i.1 i.2 p) - x/24 - z i

def window (P : PlaceChoices) (N : ℕ) (l y : ℝ) (i : Label) :=
  residual (sample N) (classWeight P i.1 i.2) l (1/24) y

theorem cuts (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) {l : ℝ} (hl : 0 ≤ l) (y : ℝ) :
    window P N l y = fun i => state P N z true (y+l) i - state P N z false y i := by
  funext i
  have h : reading (sample N) (classWeight P i.1 i.2) l y =
      (∑ p ∈ cut (sample N) true (y+l), classWeight P i.1 i.2 p) -
      (∑ p ∈ cut (sample N) false y, classWeight P i.1 i.2 p) := by
    simp only [reading,cut,Finset.sum_filter,← Finset.sum_sub_distrib,ite_true,Bool.false_eq_true,
      ite_false]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pulse,visit,indicator,mem_Icc]
    split_ifs <;> first | ring1 | exfalso; grind
  unfold window residual state
  rw [h]
  ring

/-- A single common offset is allowed for the entire path. -/
def pathCost (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) (closed : Bool) (x : ℝ) :=
  exp x * rotors (state P N z closed x)
    (skew (rightTag P) (cut (sample N) closed x) P)

theorem norm2_nonneg (v : Label → ℝ) : 0 ≤ norm2 v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (size_min i)) (sq_nonneg _)

theorem norm_diff (u v : Label → ℝ) :
    norm2 (fun i => u i - v i) ≤ 2 * (norm2 u + norm2 v) := by
  unfold norm2
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (zero_le_one.trans (size_min i)) (sq_nonneg (u i + v i))]

theorem joint_integral (P : PlaceChoices) (N : ℕ) (a b l : ℝ) :
    jointEnergy P N a b l = ∫ y in Icc a b, exp y * norm2 (window P N l y) := by
  unfold jointEnergy energy norm2 window
  simp only [Finset.mul_sum,mul_left_comm (exp _) (size _)]
  rw [integral_finsetSum labels (fun i _ =>
    (energy_int (sample N) (classWeight P i.1 i.2) a b l (1/24)).const_mul (size i))]
  simp only [integral_const_mul]

theorem joint_int (P : PlaceChoices) (N : ℕ) (a b l : ℝ) :
    IntegrableOn (fun y => exp y * norm2 (window P N l y)) (Icc a b) := by
  simp only [norm2,window,Finset.mul_sum,mul_left_comm (exp _) (size _)]
  exact integrable_finsetSum labels fun i _ =>
    (energy_int (sample N) (classWeight P i.1 i.2) a b l (1/24)).const_mul (size i)

theorem diff_bound (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) {l : ℝ} (hl : 0 ≤ l) (y : ℝ) :
    exp y * norm2 (window P N l y) ≤
    2 * (exp (-l) * pathCost P N z true (y+l) + pathCost P N z false y) := by
  rw [cuts P N z hl]
  simp only [pathCost,rotors_eq]
  refine (mul_le_mul_of_nonneg_left (norm_diff _ _) (exp_pos y).le).trans ?_
  rw [← mul_assoc (exp (-l)),← exp_add,show -l+(y+l)=y by ring]
  exact le_of_eq (by ring)

theorem integral_shift {f : ℝ → ℝ} {a b l : ℝ} (hab : a ≤ b) (hl : 0 ≤ l)
    (hi : IntegrableOn f (Icc a (b+l))) (hp : ∀ x ∈ Icc a (b+l), 0 ≤ f x) :
    IntegrableOn (fun y => f (y+l)) (Icc a b) ∧
    (∫ y in Icc a b, f (y+l)) ≤ ∫ x in Icc a (b+l), f x := by
  have hs : Icc (a+l) (b+l) ⊆ Icc a (b+l) := Icc_subset_Icc (by linarith) le_rfl
  have hab' : a+l ≤ b+l := by linarith
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab,IntervalIntegrable.comp_add_right_iff,
      intervalIntegrable_iff_integrableOn_Icc_of_le hab']
    exact hi.mono_set hs
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le hab',
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall hp)) (Filter.Eventually.of_forall hs)

theorem path_bound (P : PlaceChoices) (N : ℕ) (z : Label → ℝ) {a b l : ℝ}
    (hab : a ≤ b) (hl : 0 ≤ l) (f : ℝ → ℝ)
    (hi : IntegrableOn f (Icc a (b+l)))
    (h : ∀ x ∈ Icc a (b+l), ∀ s, pathCost P N z s x ≤ f x) :
    jointEnergy P N a b l ≤ 2*(1+exp (-l)) * ∫ x in Icc a (b+l), f x := by
  have hp (x) (hx : x ∈ Icc a (b+l)) : 0 ≤ f x := by
    refine le_trans ?_ (h x hx true)
    rw [pathCost,rotors_eq]
    exact mul_nonneg (exp_pos _).le (norm2_nonneg _)
  obtain ⟨hi',h1⟩ := integral_shift hab hl hi hp
  have hs : Icc a b ⊆ Icc a (b+l) := Icc_subset_Icc le_rfl (by linarith)
  have h2 := setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Icc).mpr
    (Filter.Eventually.of_forall hp)) (Filter.Eventually.of_forall hs)
  rw [joint_integral]
  have hint := hi'.const_mul (exp (-l))
  refine (setIntegral_mono_on (joint_int P N a b l)
    ((hint.add (hi.mono_set hs)).const_mul (2:ℝ)) measurableSet_Icc ?_).trans ?_
  · intro y hy
    have hy' : y+l ∈ Icc a (b+l) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (diff_bound P N z hl y).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h _ hy' true) (exp_pos _).le)
      (h _ (hs hy) false)) (by norm_num))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hint (hi.mono_set hs),integral_const_mul]
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (exp_pos (-l)).le]

end
end CylinderBand.Order
#print axioms CylinderBand.Order.cuts
#print axioms CylinderBand.Order.norm2_nonneg
#print axioms CylinderBand.Order.norm_diff
#print axioms CylinderBand.Order.joint_integral
#print axioms CylinderBand.Order.joint_int
#print axioms CylinderBand.Order.diff_bound
#print axioms CylinderBand.Order.integral_shift
#print axioms CylinderBand.Order.path_bound
