import RayTail

/-! ## The exact reference test is paid for by the prime total -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {T h z R A Z : ℝ} {P N : ℕ}
variable {K : Type} [Field K] [NumberField K]

def expense (K : Type) [Field K] [NumberField K] (N : ℕ) (R A : ℝ) :=
  initial R A + 2*tailRate K N R A

lemma initial_nn (ha : 0 ≤ A) : 0 ≤ initial R A := by
  have := scale_pos (R+A)
  unfold initial
  positivity

lemma expense_nn (ha : 0 ≤ A) : 0 ≤ expense K N R A :=
  add_nonneg (initial_nn ha) (mul_nonneg (by norm_num) tailRate_nonneg)

lemma score_sum (K : Type) [Field K] [NumberField K] (S : Finset Prime) (z : ℝ) (f : ℝ → ℝ) :
    score S (pooled K) z f = ∑ g : Gal(K/ℚ), score S (ordinary g) z f := by
  unfold score pooled
  simp_rw [sum_mul]
  rw [sum_comm]

lemma read_blend (w : Weight) (s : Late h T) (d : Width h R A N)
    (al : A ≤ log T) (hz : z ∈ Set.Icc (T-R) T) :
    score (strip T) w z (blend N A (reach T)) =
      (∫ u in (0:ℝ)..(reach T), spread w A z u) / (N*massK (reach T)) := by
  have cov (u) (hu : u ∈ Set.Icc (0:ℝ) (reach T)) (p : Prime)
      (a : z-A-u ≤ loc p) (b : loc p < z+A-u) : p ∈ strip T := by
    unfold reach at hu
    apply mem_segment.mpr
    constructor <;> linarith only [a,b,hz.1,hz.2,hu.1,hu.2,al,d.wide,s.log0]
  rw [← smooth_score w d.ap.le (reach_pos s) cov]
  simp only [score,blend,← mul_div_assoc,← sum_div]

variable [IsGalois ℚ K]

lemma stored_mass (s : Late h T) (d : Width h R A N) (hp : 1 ≤ P)
    (al : A ≤ log T) (hz : z ∈ Set.Icc (T-R) T)
    (ok : valid K (T-R-A)) (hZ : 1 ≤ Z) (past : earlier K (P+3) h Z T) :
    2*A*massK (reach T) - expense K N R A*Z*loss P T ≤
      ∫ u in (0:ℝ)..(reach T), spread (pooled K) A z u := by
  have top : reach T ≤ T+A := by unfold reach;linarith only [s.wide,s.ht,d.ap]
  have big : 0 ≤ T+A := (reach_pos s).trans top
  have full := full_lower s d al hz hp big (add_le_add hz.2 le_rfl) ok
  have tail := tail_bound s d al hz (zero_le_one.trans hZ) past top
  have join := intervalIntegral.integral_add_adjacent_intervals
    (spread_int (pooled K) d.ap.le z 0 _ (reach_pos s)) (spread_int _ d.ap.le z _ _ top)
  have pay : initial R A*loss P T ≤ initial R A*Z*loss P T :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (initial_nn d.ap.le) hZ) (loss_pos P s.st).le
  unfold expense
  linarith only [full,tail,join,pay]

theorem anchor (s : Late h T) (d : Width h R A N) (hp : 1 ≤ P)
    (al : A ≤ log T) (ok : valid K (T-R-A)) (hZ : 1 ≤ Z) (past : earlier K (P+3) h Z T) :
    anchored K h T R (expense K N R A*Z*loss P T) (blend N A (reach T)) := by
  intro z hz
  have l : log 2 ≤ reach T := by unfold reach;linarith only [log_two.2,s.log1]
  have den := (d.weight l).1
  have e : 0 ≤ expense K N R A*Z*loss P T :=
    mul_nonneg (mul_nonneg (expense_nn d.ap.le) (zero_le_one.trans hZ)) (loss_pos _ s.st).le
  rw [← score_sum,read_blend _ s d al hz,le_div_iff₀ (by linarith only [den])]
  refine le_trans ?_ (stored_mass s d hp al hz ok hZ past)
  rw [sub_mul,d.equal]
  linarith only [le_mul_of_one_le_right e (by linarith only [den] : 1 ≤ N*massK (reach T))]

#print axioms read_blend
#print axioms stored_mass
#print axioms anchor
end OrbArithmetic.Sharp
