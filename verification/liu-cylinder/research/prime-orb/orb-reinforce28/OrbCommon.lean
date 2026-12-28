import RateLength
import ArcVolume
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists

/-! A common low point survives when the direction is chosen after the dilation.
The proof needs control of the union of the actual high sets. -/
noncomputable section
namespace OrbArithmetic.Common
open Filter Real NumberField MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open OrbArithmetic.Windows OrbArithmetic.Points
open scoped Topology Classical
open private eventually_log from OrbitSchedule
set_option linter.concreteInstances false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def Dip (K : Type) [Field K] [NumberField K] (s : Scale q P) (F : ℝ) : Prop :=
  ∃ u ∈ s.H.carrier, ∀ g : Gal(K/ℚ),
    s.core.weight (u/s.X) (primeWeight g) < log q / Module.finrank ℚ K + F/s.m

theorem common_point {s : Scale q P} {F W : ℝ} (hw : 0 ≤ W)
    (h : volume (exceptions K s F) ≤ ENNReal.ofReal W)
    (wide : W < s.H.logLength) : Dip K s F := by
  by_contra no
  unfold Dip at no
  have sub : (fun z : ℝ => z + log s.X) ⁻¹' logs s.H ⊆ exceptions K s F := by
    intro z hz
    have mem : exp (z+log s.X) ∈ s.H.carrier := hz
    rw [exp_add,exp_log s.X_pos] at mem
    by_contra outside
    apply no
    refine ⟨_,mem,fun g => ?_⟩
    rw [mul_div_cancel_right₀ _ s.X_pos.ne']
    apply lt_of_not_ge
    intro hg
    apply outside
    refine Set.mem_iUnion.mpr ⟨g,?_⟩
    exact ⟨(le_div_iff₀ s.X_pos).mpr (s.regH.subset mem).2,hg⟩
  have a := (measure_mono (μ := volume) sub).trans h
  rw [measure_preimage_add_right,volume_logs,ENNReal.ofReal_le_ofReal_iff hw] at a
  exact wide.not_ge a

theorem Dip.raise {s : Scale q P} {F G : ℝ} (h : Dip K s F) (le : F ≤ G) : Dip K s G := by
  obtain ⟨u,mem,small⟩ := h
  exact ⟨u,mem,fun g => (small g).trans_le (add_le_add le_rfl
    (div_le_div_of_nonneg_right le (Nat.cast_nonneg _)))⟩

theorem length_grows (q : ℕ) (P : ScaleParams) (W : ℝ) :
    ∀ᶠ s in Scale.large q P, W < s.H.logLength := by
  have lim : Tendsto (fun s : Scale q P => log s.m) (Scale.large q P) atTop :=
    tendsto_log_atTop.comp Scale.tendsto_m_real
  have pos := pow_pos P.c_pos 2
  filter_upwards [lim.eventually (eventually_gt_atTop (W/P.c^2))] with s hs
  exact lt_of_lt_of_le ((div_lt_iff₀' pos).mp hs) (length_lower s)

theorem from_volume {A W : ℝ} (hw : 0 < W)
    (h : ∀ᶠ s in Scale.large q P,
      volume (exceptions K s (A*log s.m)) ≤ ENNReal.ofReal W) :
    ∀ᶠ s in Scale.large q P, Dip K s s.b := by
  filter_upwards [h,length_grows q P W,eventually_log A] with s small wide fits
  exact (common_point hw.le small wide).raise fits

variable [IsGalois ℚ K]

theorem logarithmic (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ s in Scale.large Q.q P, Dip K s (A*log s.m) := by
  obtain ⟨A,W,ha,hw,late⟩ := Points.simultaneous Q hq P
  refine ⟨A,ha,?_⟩
  filter_upwards [late,length_grows Q.q P W] with s cap wide
  exact common_point hw.le cap wide

theorem at_base (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, Dip K s s.b := by
  obtain ⟨A,_,h⟩ := logarithmic Q hq P
  filter_upwards [h,eventually_log A] with s small fits
  exact small.raise fits

#print axioms common_point
#print axioms length_grows
#print axioms logarithmic
#print axioms at_base
end OrbArithmetic.Common
