import ArcTest

/-! ## One set of bounded log volume for all directions on the infinite tail -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

def exceptions (K : Type) [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (F : ℝ) :=
  ⋃ g : Gal(K/ℚ), spike s (Module.finrank ℚ K) (primeWeight g) F

def coefficient (d C : ℕ) (E : ℝ) : ℝ := offset d E 0 + 2*(3*(C:ℝ)+1)
def allowance (d : ℕ) (E : ℝ) : ℝ := 4 * lengthNeeded d E 0 * d

lemma const_pos {d C : ℕ} {E : ℝ} (hd : 0 < d) (he : 0 ≤ E) :
    0 < coefficient d C E ∧ 0 < allowance d E := by
  have := offset_pos hd he (le_refl (0:ℝ))
  have := lengthNeeded_pos hd he (le_refl (0:ℝ))
  unfold coefficient allowance
  constructor <;> positivity

lemma group_bound (S : Gal(K/ℚ) → Set ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ g, volume (S g) ≤ ENNReal.ofReal B) :
    volume (⋃ g, S g) ≤ ENNReal.ofReal (B * Module.finrank ℚ K) := by
  have hc : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  refine (measure_iUnion_fintype_le volume S).trans ?_
  refine le_trans (Finset.sum_le_sum (fun g _ => h g)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,ENNReal.ofReal_mul hb,
    ENNReal.ofReal_natCast,mul_comm]

theorem TestAt.all {C : ℕ} {E : ℝ} {s : Scale Q.q sa}
    (test : TestAt Q s C E) (hq : 1000000 ≤ Q.q) (ok : Ready Q (C+0) s) (he : 0 ≤ E) :
    volume (exceptions K s (coefficient (Module.finrank ℚ K) C E * log s.m)) ≤
      ENNReal.ofReal (allowance (Module.finrank ℚ K) E) := by
  have hk := lengthNeeded_pos (d := Module.finrank ℚ K) Module.finrank_pos he (le_refl (0:ℝ))
  refine group_bound _ (by positivity) fun g => (test.bound hq ok he ?_ g).le
  have hm : 1 ≤ log (s.m:ℝ) := (le_log_iff_exp_le (by linarith [ok.tall])).mpr
    (by linarith [ok.tall,exp_one_lt_three])
  unfold coefficient depth
  rw [Nat.add_zero]
  linarith only [le_mul_of_one_le_right
    (offset_pos (d := Module.finrank ℚ K) Module.finrank_pos he (le_refl (0:ℝ))).le hm]

theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ s in Scale.large Q.q sa,
      volume (exceptions K s (A*log s.m)) ≤ ENNReal.ofReal B := by
  obtain ⟨C,E,he,late⟩ := fixed_test Q hq sa
  obtain ⟨ha,hb⟩ := const_pos (C := C) (d := Module.finrank ℚ K) Module.finrank_pos he.le
  refine ⟨_,_,ha,hb,?_⟩
  filter_upwards [late,ready Q sa (C+0)] with s hs ok
  exact hs.all hq ok he.le

#print axioms TestAt.all
#print axioms simultaneous
end OrbArithmetic.Points
