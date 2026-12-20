import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
The area kernel on the prime cylinder. A tent represents the deviation of
one translated prime-power term from the line between the endpoints.
The coordinate with the character mark has no smooth centre.
-/
noncomputable section
set_option autoImplicit false
open Set intervalIntegral
namespace FieldTarget.Spire.Orders.PrimePairArea

def tent (a x : ℝ) := min x a - x*a

def moment (f : ℝ → ℝ) (b : ℝ) :=
  (∫ x in (0:ℝ)..b, f x) - b * ∫ x in (0:ℝ)..1, f x

def kernel (a b : ℝ) := min a b * (1-max a b) * (b-a)

theorem tent_continuous (a : ℝ) : Continuous (tent a) :=
  (continuous_id.min continuous_const).sub (continuous_id.mul continuous_const)

theorem left {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    (∫ x in (0:ℝ)..b, tent a x) = (1-a)*b^2/2 := by
  have hp : (∫ x in (0:ℝ)..b, tent a x) = ∫ x in (0:ℝ)..b, (1-a)*x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    rw [tent,min_eq_left (hx.2.trans h)]
    ring
  rw [hp,integral_const_mul,integral_id]
  ring

theorem right {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (∫ x in (0:ℝ)..b, tent a x) = a*(1-a)/2-a*(1-b)^2/2 := by
  have hp : (∫ x in a..b, tent a x) = ∫ x in a..b, a - a*x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le h] at hx
    rw [tent,min_eq_right hx.1]
    ring
  rw [← integral_add_adjacent_intervals
    ((tent_continuous a).intervalIntegrable (0:ℝ) a)
    ((tent_continuous a).intervalIntegrable a b),left ha le_rfl,hp,
    integral_sub (f:=fun _ => a) (g:=fun x => a*x) intervalIntegrable_const
      ((show Continuous (fun x : ℝ => a*x) from continuous_const.mul continuous_id).intervalIntegrable a b),
    integral_const_mul,integral_id,integral_const,smul_eq_mul]
  ring

theorem whole {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..1, tent a x) = a*(1-a)/2 := by
  rw [right ha.1 ha.2]
  ring

theorem ordered {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    2*moment (tent a) b = kernel a b := by
  rw [moment,whole ha,kernel]
  rcases le_total a b with h|h
  · rw [right ha.1 h,min_eq_left h,max_eq_right h]
    ring
  · rw [left hb.1 h,min_eq_right h,max_eq_left h]
    ring

theorem flip (a b : ℝ) : kernel b a = -kernel a b := by
  rw [kernel,kernel,min_comm,max_comm]
  ring

/-- The weights may have either sign. Equal prime-power marks drop out. -/
theorem pair {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (u v m n : ℝ) :
    (n*v*(u*moment (tent a) b) + m*u*(v*moment (tent b) a))/3 =
      u*v*(n-m)*kernel a b/6 := by
  have h₁ : moment (tent a) b = kernel a b/2 := by linarith [ordered ha hb]
  have h₂ : moment (tent b) a = -kernel a b/2 := by linarith [ordered hb ha, flip a b]
  rw [h₁,h₂]
  ring

theorem same_mark {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (u v m : ℝ) :
    (m*v*(u*moment (tent a) b) + m*u*(v*moment (tent b) a))/3 = 0 := by
  rw [pair ha hb]
  ring

structure Knot where
  v : ℝ
  inside : v ∈ Icc (0:ℝ) 1
  weight : ℝ
  mark : ℝ

def wave (a : Knot) (s : ℝ) := a.weight * tent a.v s

theorem wave_continuous (a : Knot) : Continuous (wave a) :=
  continuous_const.mul (tent_continuous _)

variable {ι : Type*} (S : Finset ι) (z : ι → Knot) (C : ℝ → ℝ)

def even (s : ℝ) := C s + ∑ i ∈ S, wave (z i) s

theorem integrate_even (hc : Continuous C) (v : ℝ) :
    (∫ s in (0:ℝ)..v, even S z C s) =
      (∫ s in (0:ℝ)..v, C s) + ∑ i ∈ S, (z i).weight * ∫ s in (0:ℝ)..v, tent (z i).v s := by
  have h : ∀ i ∈ S, IntervalIntegrable (wave (z i)) MeasureTheory.volume 0 v :=
    fun i _ => (wave_continuous _).intervalIntegrable _ _
  have ht : Continuous (fun s => ∑ i ∈ S, wave (z i) s) :=
    continuous_finsetSum _ fun i _ => wave_continuous _
  unfold even
  rw [integral_add (hc.intervalIntegrable _ _) (ht.intervalIntegrable _ _),
    integral_finsetSum (f:=fun i => wave (z i)) h]
  simp_rw [wave,integral_const_mul]

theorem read_even (hc : Continuous C) (v : ℝ) :
    moment (even S z C) v =
      moment C v + ∑ i ∈ S, (z i).weight * moment (tent (z i).v) v := by
  unfold moment
  rw [integrate_even S z C hc,integrate_even S z C hc,mul_add,
    Finset.mul_sum]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  have comm : (∑ i ∈ S, v*((z i).weight * ∫ s in (0:ℝ)..1, tent (z i).v s)) =
      ∑ i ∈ S, (z i).weight * (v*∫ s in (0:ℝ)..1, tent (z i).v s) :=
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [comm]
  ring

def reading (f : ℝ → ℝ) : ℝ :=
  (∑ j ∈ S, (z j).mark*(z j).weight * moment f (z j).v)/3

def entry (a b : Knot) : ℝ := b.mark*b.weight*(a.weight*moment (tent a.v) b.v)
def term (a b : Knot) : ℝ := a.weight*b.weight*(b.mark-a.mark)*kernel a.v b.v/6

theorem comb (a b : Knot) :
    (entry a b + entry b a)/3 = term a b := pair a.inside b.inside ..

/-- Use a half weight on the ordered double sum. The diagonal vanishes.
Coincident positions and signed real weights are allowed. -/
theorem divide (hc : Continuous C) :
    reading S z (even S z C) =
      reading S z C + (∑ j ∈ S, ∑ i ∈ S, term (z i) (z j))/2 := by
  have h : reading S z (even S z C) =
      reading S z C + (∑ j ∈ S, ∑ i ∈ S, entry (z i) (z j))/3 := by
    unfold reading entry
    simp_rw [read_even S z C hc,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    ring
  have hflip : (∑ j ∈ S, ∑ i ∈ S, entry (z j) (z i)) =
      ∑ j ∈ S, ∑ i ∈ S, entry (z i) (z j) := Finset.sum_comm
  rw [h]
  simp_rw [← comb,← Finset.sum_div,Finset.sum_add_distrib]
  rw [hflip]
  ring

/-- At a corner we use the left derivative. Endpoint choices have zero mass. -/
def slope (v x : ℝ) := Set.indicator {s | s ≤ v} (fun _ => (1:ℝ)) x - v

theorem test {f : ℝ → ℝ} (hf : Continuous f) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun s => f s * slope v s) MeasureTheory.volume 0 1 ∧
    (∫ s in (0:ℝ)..1, f s * slope v s) = moment f v := by
  have he : (fun s => f s * slope v s) =
      fun s => Set.indicator {x | x ≤ v} f s - v * f s := by
    funext s
    unfold slope
    by_cases h : s ≤ v
    · rw [Set.indicator_of_mem (show s ∈ {x | x ≤ v} from h),
        Set.indicator_of_mem (show s ∈ {x | x ≤ v} from h)]
      ring
    · rw [Set.indicator_of_notMem (show s ∉ {x | x ≤ v} from h),
        Set.indicator_of_notMem (show s ∉ {x | x ≤ v} from h)]
      ring
  have hi : IntervalIntegrable (Set.indicator {x | x ≤ v} f)
      MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hf.intervalIntegrable 0 1)).indicator measurableSet_Iic
  have hj : IntervalIntegrable (fun s => v*f s) MeasureTheory.volume 0 1 :=
    (show Continuous (fun s => v*f s) from continuous_const.mul hf).intervalIntegrable _ _
  change IntervalIntegrable (fun s => f s * slope v s) _ _ _ ∧
    intervalIntegral (fun s => f s * slope v s) _ _ _ = _
  rw [he]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_indicator hv,integral_const_mul,moment]

def velocity (s : ℝ) :=
  ∑ i ∈ S, (z i).mark*(z i).weight * slope (z i).v s

theorem velocity_reading (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s in (0:ℝ)..1, f s * velocity S z s)/3 = reading S z f := by
  have he (s : ℝ) : f s * velocity S z s =
      ∑ i ∈ S, (z i).mark*(z i).weight * (f s * slope (z i).v s) := by
    rw [velocity,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hi : ∀ i ∈ S, IntervalIntegrable
      (fun s => (z i).mark*(z i).weight * (f s * slope (z i).v s))
        MeasureTheory.volume 0 1 :=
    fun i _ => (test hf (z i).inside).1.const_mul _
  simp_rw [he]
  rw [integral_finsetSum (f := fun i s =>
    (z i).mark*(z i).weight * (f s * slope (z i).v s)) hi,reading]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,(test hf (z i).inside).2]

theorem area_formula (hc : Continuous C) :
    (∫ s in (0:ℝ)..1, even S z C s * velocity S z s)/3 =
      reading S z C + (∑ j ∈ S, ∑ i ∈ S, term (z i) (z j))/2 := by
  have hf : Continuous (even S z C) :=
    hc.add (continuous_finsetSum _ fun i _ => wave_continuous (z i))
  rw [velocity_reading _ _ _ hf,divide S z C hc]

def before (a b : Knot) : ℝ :=
  if a.v < b.v then a.weight*b.weight*(b.mark-a.mark)*a.v*(1-b.v)*(b.v-a.v)/6 else 0

theorem ordering (a b : Knot) : term a b = before a b + before b a := by
  unfold term kernel before
  rcases lt_trichotomy a.v b.v with h|h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),min_eq_left h.le,max_eq_right h.le]
    ring
  · simp [h]
  · rw [ite_eq_right (not_lt_of_ge h.le),ite_eq_left h,min_eq_right h.le,max_eq_left h.le]
    ring

def mass (v : ℝ) (r : ℕ) :=
  ∑ i ∈ S with (z i).v < v, (z i).weight*(z i).v^r

def marked (v : ℝ) (r : ℕ) :=
  ∑ i ∈ S with (z i).v < v, (z i).mark*(z i).weight*(z i).v^r

def addKnot (b : Knot) : ℝ :=
  b.weight*(1-b.v)*(b.mark*(b.v*mass S z b.v 1 - mass S z b.v 2) -
    (b.v*marked S z b.v 1 - marked S z b.v 2))/6

theorem previous (b : Knot) :
    ∑ i ∈ S, before (z i) b = addKnot S z b := by
  simp only [before,← Finset.sum_filter,addKnot,mass,marked,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Only the first two ordinary and marked moments of the earlier
knots are needed. Equal positions may be processed in one batch. -/
theorem scan (hc : Continuous C) :
    (∫ s in (0:ℝ)..1, even S z C s * velocity S z s)/3 =
      reading S z C + ∑ j ∈ S, addKnot S z (z j) := by
  have h : (∑ j ∈ S, ∑ i ∈ S, before (z j) (z i)) =
      ∑ j ∈ S, ∑ i ∈ S, before (z i) (z j) := Finset.sum_comm
  rw [area_formula S z C hc]
  simp_rw [ordering,Finset.sum_add_distrib]
  rw [h,add_self_div_two]
  simp_rw [previous]

theorem slope_primitive {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    IntervalIntegrable (slope v) MeasureTheory.volume 0 t ∧
    (∫ s in (0:ℝ)..t, slope v s) = tent v t := by
  have hi : IntervalIntegrable (Set.indicator {x | x ≤ v} (fun _ : ℝ => (1:ℝ)))
      MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp
      (show IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 t from
        intervalIntegrable_const)).indicator measurableSet_Iic
  have he : (∫ s in (0:ℝ)..t, Set.indicator {x | x ≤ v} (fun _ => (1:ℝ)) s)
      = min t v := by
    rcases le_total v t with h|h
    · rw [intervalIntegral.integral_indicator (show v ∈ Icc (0:ℝ) t from ⟨hv,h⟩),
        min_eq_right h,integral_one,sub_zero]
    · rw [min_eq_left h]
      have hh : (∫ s in (0:ℝ)..t, Set.indicator {x | x ≤ v} (fun _ => (1:ℝ)) s) =
          ∫ _s in (0:ℝ)..t, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact Set.indicator_of_mem (show s ∈ {x | x ≤ v} from hs.2.trans h) _
      rw [hh,integral_one,sub_zero]
  refine ⟨hi.sub intervalIntegrable_const,?_⟩
  unfold slope
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,he,
    integral_const,smul_eq_mul,sub_zero,tent]

theorem primitive {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, velocity S z s) =
      ∑ i ∈ S, (z i).mark*(z i).weight*tent (z i).v t := by
  have hi : ∀ i ∈ S, IntervalIntegrable
      (fun s => (z i).mark*(z i).weight * slope (z i).v s) MeasureTheory.volume 0 t :=
    fun i _ => (slope_primitive (z i).inside.1 ht).1.const_mul _
  unfold velocity
  rw [integral_finsetSum (f:=fun i s => (z i).mark*(z i).weight * slope (z i).v s) hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,(slope_primitive (z i).inside.1 ht).2]

#print axioms slope_primitive
#print axioms primitive
#print axioms tent_continuous
#print axioms left
#print axioms right
#print axioms whole
#print axioms ordered
#print axioms flip
#print axioms pair
#print axioms same_mark
#print axioms wave_continuous
#print axioms integrate_even
#print axioms read_even
#print axioms comb
#print axioms divide
#print axioms test
#print axioms velocity_reading
#print axioms area_formula
#print axioms ordering
#print axioms previous
#print axioms scan

end FieldTarget.Spire.Orders.PrimePairArea
