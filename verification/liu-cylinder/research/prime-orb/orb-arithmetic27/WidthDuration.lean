import WidthArea

/-! ## A bound on the duration of any uninterrupted prime surplus -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open MeasureTheory
open scoped ENNReal
variable {A B : Set ℝ} {l r : ℝ}

lemma Good.persistent (h : Good K s) (g : Gal(K/ℚ)) (lr : l ≤ r)
    (hr : exp r ≤ s.b/s.X) {F : ℝ}
    (high : ∀ z ∈ Set.Ioc l r, log q/Module.finrank ℚ K + F/s.m ≤
      s.core.weight (exp z) (primeWeight g)) :
    F*(r-l)*(s.b:ℝ)^48 ≤ log q := by
  have d := (interchange s.regL.subset l r (ordinary g)).1
  have low := setIntegral_mono_on
    (integrableOn_const (C := log q/Module.finrank ℚ K + F/s.m)
      (by simp : volume (Set.Ioc l r) ≠ ⊤)) d measurableSet_Ioc
    (fun z hz => (high z hz).trans (outer _ g _))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le lr] at low
  have top := (abs_le.mp (h.average s.regL.subset lr hr g).1).2
  rw [s.regL.fundamental.length,area] at top
  have cut : F*(r-l)/s.m ≤ log q * toll s := by
    simp only [div_eq_mul_inv] at low top ⊢
    linarith only [low,top]
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have m : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  rw [toll] at cut
  field_simp at cut
  linarith only [cut]

theorem Good.duration (h : Good K s) (g : Gal(K/ℚ))
    (lr : l ≤ r) (hr : exp r ≤ s.b) {F : ℝ}
    (high : ∀ z ∈ Set.Ioc l r, log q/Module.finrank ℚ K + F/s.m ≤
      s.core.weight (exp z/s.X) (primeWeight g⁻¹)) :
    F*(r-l)*(s.b:ℝ)^48 ≤ log q := by
  have u : exp (r-log s.X) ≤ s.b/s.X := by
    rw [exp_sub,exp_log s.X_pos]
    exact div_le_div_of_nonneg_right hr s.X_pos.le
  have v := h.persistent g⁻¹ (show l-log s.X ≤ r-log s.X by linarith only [lr]) u (F := F)
  rw [show r-log s.X-(l-log s.X) = r-l by ring] at v
  apply v
  intro y hy
  have mem : y + log s.X ∈ Set.Ioc l r :=
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  simpa only [exp_add,exp_log s.X_pos,mul_div_cancel_right₀ _ s.X_pos.ne'] using high _ mem

theorem Good.short (h : Good K s) (g : Gal(K/ℚ)) (lr : l ≤ r) (hr : exp r ≤ s.b)
    (high : ∀ z ∈ Set.Ioc l r, log q/Module.finrank ℚ K + s.b/(s.m:ℝ) ≤
      s.core.weight (exp z/s.X) (primeWeight g⁻¹)) :
    r-l ≤ log q/(s.b:ℝ)^49 := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.duration g lr hr high]

#print axioms Good.persistent
#print axioms Good.duration
#print axioms Good.short
end OrbArithmetic.Peak
