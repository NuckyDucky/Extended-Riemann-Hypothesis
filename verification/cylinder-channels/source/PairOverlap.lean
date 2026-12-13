import BandArea

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

/-- The weight is zero for disjoint or just-touching visits. -/
def kernel (a b l : ℝ) (p q : ℕ) :=
  max (exp (min b (min (log p) (log q))) -
    exp (max a (max (log p-l) (log q-l)))) 0

def prodFn (l : ℝ) (p q : ℕ) (y : ℝ) :=
  exp y * (pulse l p (w p) y * pulse l q (w q) y)
def term (a b l : ℝ) (p q : ℕ) := w p * w q * kernel a b l p q
def center (a b l c : ℝ) :=
  (l*c)^2 * max (exp b-exp a) 0 - 2*(l*c) * ∑ p ∈ S, w p * kernel a b l p p
def energy (a b l c : ℝ) := ∫ y in Icc a b, exp y * (residual S w l c y)^2

theorem exp_box : (∫ y in Icc a b, exp y) = max (exp b-exp a) 0 := by
  rcases le_or_gt a b with h|h
  · rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr h)),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h,integral_exp]
  · rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr h.le)),Icc_eq_empty_of_lt h]
    simp

theorem prod_indicator (p q : ℕ) :
    prodFn w l p q = (visit l p ∩ visit l q).indicator (fun y => w p*w q*exp y) := by
  funext y
  by_cases hp : y ∈ visit l p <;> by_cases hq : y ∈ visit l q <;>
    simp [prodFn,pulse,indicator,hp,hq]
  ring

theorem prod_int (p q : ℕ) : IntegrableOn (prodFn w l p q) (Icc a b) := by
  rw [prod_indicator]
  exact (Continuous.integrableOn_Icc (by fun_prop : Continuous (fun y => w p*w q*exp y))).indicator
    (measurableSet_Icc.inter measurableSet_Icc)

theorem prod_eval (p q : ℕ) :
    (∫ y in Icc a b, prodFn w l p q y) = term w a b l p q := by
  rw [prod_indicator,visit,visit,setIntegral_indicator (measurableSet_Icc.inter measurableSet_Icc),
    integral_const_mul,Icc_inter_Icc,Icc_inter_Icc,exp_box]
  rfl

theorem linear_eval (p : ℕ) :
    (∫ y in Icc a b, exp y * pulse l p (w p) y) = w p * kernel a b l p p := by
  have h : (fun y => exp y * pulse l p (w p) y) =
      (visit l p).indicator (fun y => w p*exp y) := by
    funext y
    by_cases hp : y ∈ visit l p <;> simp [pulse,indicator,hp,mul_comm]
  rw [show (∫ y in Icc a b, exp y * pulse l p (w p) y) =
      ∫ y in Icc a b, (visit l p).indicator (fun y => w p*exp y) y from
        congrArg (fun f : ℝ → ℝ => ∫ y in Icc a b, f y) h,visit,
    setIntegral_indicator measurableSet_Icc,integral_const_mul,Icc_inter_Icc,exp_box,
    kernel,min_self,max_self]

theorem linear_sum :
    (∫ y in Icc a b, exp y * reading S w l y) =
      ∑ p ∈ S, w p * kernel a b l p p := by
  have hi (p : ℕ) : IntegrableOn (fun y => exp y * pulse l p (w p) y) (Icc a b) :=
    IntegrableOn.continuousOn_mul continuous_exp.continuousOn
      (pulse_int l p _).integrableOn isCompact_Icc
  simp only [reading,Finset.mul_sum]
  rw [integral_finsetSum S fun p _ => hi p]
  exact Finset.sum_congr rfl fun p _ => linear_eval w a b l p

theorem expansion :
    (fun y => exp y * (residual S w l c y)^2) =
    fun y => ((∑ p ∈ S, ∑ q ∈ S, prodFn w l p q y) + (l*c)^2 * exp y) -
      2*(l*c)*(exp y * reading S w l y) := by
  funext y
  have h : exp y * (reading S w l y)^2 = ∑ p ∈ S, ∑ q ∈ S, prodFn w l p q y := by
    simp only [reading,pow_two,Finset.sum_mul,Finset.mul_sum,prodFn]
    rw [Finset.sum_comm]
  rw [← h,residual]
  ring

theorem energy_int : IntegrableOn (fun y => exp y * (residual S w l c y)^2) (Icc a b) := by
  rw [expansion]
  have hlin : IntegrableOn (fun y => exp y * reading S w l y) (Icc a b) :=
    IntegrableOn.continuousOn_mul continuous_exp.continuousOn (reading_int S w l).integrableOn
      isCompact_Icc
  exact ((integrable_finsetSum S fun p _ => integrable_finsetSum S fun q _ =>
    prod_int w a b l p q).add ((continuous_exp.integrableOn_Icc).const_mul _)).sub
      (hlin.const_mul _)

theorem energy_eq :
    energy S w a b l c = (∑ p ∈ S, ∑ q ∈ S, term w a b l p q) + center S w a b l c := by
  have hlin : IntegrableOn (fun y => exp y * reading S w l y) (Icc a b) :=
    IntegrableOn.continuousOn_mul continuous_exp.continuousOn (reading_int S w l).integrableOn
      isCompact_Icc
  have hi (p : ℕ) := integrable_finsetSum S fun q _ =>
    (show Integrable (prodFn w l p q) (volume.restrict (Icc a b)) from prod_int w a b l p q)
  have hd := integrable_finsetSum S fun p _ => hi p
  have he : Integrable (fun y => (l*c)^2 * exp y) (volume.restrict (Icc a b)) :=
    Integrable.const_mul continuous_exp.integrableOn_Icc _
  unfold energy
  have hboth : Integrable (fun y => (∑ p ∈ S, ∑ q ∈ S, prodFn w l p q y) + (l*c)^2 * exp y)
      (volume.restrict (Icc a b)) := hd.add he
  rw [expansion,integral_sub hboth (Integrable.const_mul hlin (2*(l*c))),integral_add hd he,
    integral_const_mul,exp_box,integral_const_mul,linear_sum,
    integral_finsetSum S (fun p _ => hi p),center,← add_sub_assoc]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum S (fun q _ => prod_int w a b l p q)]
  exact Finset.sum_congr rfl fun q _ => prod_eval w a b l p q

end
end CylinderBand

#print axioms CylinderBand.exp_box
#print axioms CylinderBand.prod_indicator
#print axioms CylinderBand.prod_int
#print axioms CylinderBand.prod_eval
#print axioms CylinderBand.linear_eval
#print axioms CylinderBand.linear_sum
#print axioms CylinderBand.expansion
#print axioms CylinderBand.energy_int
#print axioms CylinderBand.energy_eq
