import RayChange

/-! ## Convert the prime weights to theta and count weights -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points
variable {K : Type} [Field K] [NumberField K]

def thetaWeight (g : Gal(K/ℚ)) (p : Prime) := mass g p * log p.val
def countFactor (u : ℝ) := exp u / u
def countDeriv (u : ℝ) := (exp u * u - exp u) / u^2

lemma exp_weight (g : Gal(K/ℚ)) :
    reweighted (ordinary g) exp = thetaWeight g := by
  funext p
  have pp := ppos p
  rw [reweighted,loc,exp_log pp,thetaWeight,ordinary]
  field_simp

lemma count_weight (g : Gal(K/ℚ)) :
    reweighted (ordinary g) countFactor = mass g := by
  funext p
  have pp := ppos p
  have pl : 0 < log p.val := loc_pos p
  rw [reweighted,countFactor,loc,exp_log pp,ordinary]
  field_simp

lemma exp_exact (M : ℕ) (u : ℝ) :
    |exp u| * loss M u = floorScale u * u^M := by
  have := scale_pos u
  rw [abs_of_pos (exp_pos _),loss,← scale_sq]
  field_simp

lemma exp_calibrated (M : ℕ) : Calibrated exp exp M M where
  der := fun x _ => hasDerivAt_exp x
  cont := fun _ _ => continuous_exp.continuousAt
  slope := fun _ _ => le_rfl
  size := fun u _ => (exp_exact M u).le

lemma count_calibrated (L : ℕ) : Calibrated countFactor countDeriv (L+1) L where
  der x hx := by
    have p : 0 < x := by linarith only [hx]
    have h := (hasDerivAt_exp x).fun_div (hasDerivAt_id' x) p.ne'
    rw [mul_one] at h
    exact h
  cont x hx := by
    have p : 0 < x := by linarith only [hx]
    unfold countDeriv
    exact (continuous_exp.continuousAt.mul continuousAt_id |>.sub continuous_exp.continuousAt).div
      (continuousAt_id.pow 2) (by change x^2 ≠ 0; positivity)
  slope u hu := by
    have p : 0 < u := by linarith only [hu]
    have q := exp_pos u
    rw [countFactor,abs_of_pos (div_pos q p),countDeriv,abs_le]
    constructor <;> field_simp <;> linarith only [hu]
  size u hu := by
    have p : 0 < u := by linarith only [hu]
    have s := scale_pos u
    exact le_of_eq (by
      rw [countFactor,abs_of_pos (div_pos (exp_pos _) p),loss,pow_succ,← scale_sq];field_simp)

def Li (Y : ℝ) := ∫ v in (2:ℝ)..Y, 1 / log v

lemma count_integral {x y : ℝ} (hx : 1/2 ≤ x) (xy : x ≤ y) :
    (∫ u in x..y, countFactor u) = ∫ v in (exp x)..(exp y), 1 / log v := by
  have c : ContinuousOn (fun v : ℝ => 1/log v) (exp '' Set.uIcc x y) := by
    refine continuousOn_const.div (continuousOn_id.log ?_) ?_
    · rintro _ ⟨u,_,rfl⟩
      exact (exp_pos u).ne'
    · rintro _ ⟨u,hu,rfl⟩
      rw [Set.uIcc_of_le xy] at hu
      change log (exp u) ≠ 0
      rw [log_exp];linarith only [hu.1,hx]
  rw [← intervalIntegral.integral_comp_mul_deriv' (f' := exp) (fun u _ => hasDerivAt_exp u)
    continuous_exp.continuousOn c]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Function.comp_apply,log_exp,countFactor]
  ring

#print axioms exp_weight
#print axioms count_weight
#print axioms exp_calibrated
#print axioms count_calibrated
#print axioms count_integral
end OrbArithmetic.Sharp
