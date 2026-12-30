import WidthPeriod

/-! ## No distinct interior representatives in a fundamental band -/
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


theorem unique_shift {h x : ℝ} (hp : 0 < h) (ma : MeasurableSet A)
    (cov : ∀ y : ℝ, ∃ k : ℤ, y+k*h ∈ A) (len : volume A = ENNReal.ofReal h)
    (hx : x ∈ interior A) {k : ℤ} (hk : x+k*h ∈ interior A) : k = 0 := by
  by_contra ne
  let d : ℝ := k*h
  have nd : d ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ne) hp.ne'
  have big : 0 < |d| := abs_pos.mpr nd
  let S := interior A ∩ translate (interior A) d ∩ Set.Ioo (x-|d|/2) (x+|d|/2)
  have op : IsOpen S :=
    (isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add continuous_const))).inter
      isOpen_Ioo
  have mem : x ∈ S := ⟨⟨hx,hk⟩,by linarith only [big],by linarith only [big]⟩
  have sub : S ⊆ A := fun _ hy => interior_subset hy.1.1
  have move (y : ℝ) (hy : y ∈ S) : y+d ∈ A \ S := by
    refine ⟨interior_subset hy.1.2,?_⟩
    intro e
    rcases le_total 0 d with f|f
    · linarith only [hy.2.1,e.2.2,abs_of_nonneg f]
    · linarith only [hy.2.2,e.2.1,abs_of_nonpos f]
  have cover (y : ℝ) : ∃ n : ℤ, y+n*h ∈ A \ S := by
    obtain ⟨n,hn⟩ := cov y
    by_cases hs : y+n*h ∈ S
    · refine ⟨n+k,?_⟩
      rw [Int.cast_add,add_mul,← add_assoc]
      exact move _ hs
    · exact ⟨n,hn,hs⟩
  have fin : volume A ≠ ⊤ := by rw [len];exact ENNReal.ofReal_ne_top
  have pos : 0 < volume.real S :=
    ENNReal.toReal_pos (op.measure_pos volume ⟨x,mem⟩).ne' (measure_ne_top_of_subset sub fin)
  have e : volume A ≤ volume (A \ S) := by
    rw [len]
    exact period_le hp (ma.diff op.measurableSet) cover
  have h' : volume.real A ≤ volume.real (A \ S) :=
    ENNReal.toReal_mono (measure_ne_top_of_subset Set.sdiff_subset fin) e
  rw [measureReal_sdiff sub op.measurableSet fin] at h'
  linarith only [h',pos]


/-- A closed fundamental band admits at most one interior representative of an orbit.
Endpoints are deliberately allowed to coincide. -/
theorem interior_unique {T : Band} {Q x : ℝ} (hq : 1 < Q) (fund : T.Fundamental Q)
    (hx : x ∈ interior T.carrier) {k : ℤ} (hk : x*Q^k ∈ interior T.carrier) : k = 0 := by
  have qp : 0 < Q := zero_lt_one.trans hq
  have xp : 0 < x := T.pos_of_mem (interior_subset hx)
  have add (y : ℝ) (n : ℤ) : exp (y+n*log Q) = exp y * Q^n := by
    rw [exp_add,← log_zpow,exp_log (zpow_pos qp n)]
  have cov : ∀ y : ℝ, ∃ n : ℤ, y+n*log Q ∈ logs T := by
    intro y
    obtain ⟨n,hn⟩ := fund.covers _ (exp_pos y)
    refine ⟨n,?_⟩
    change exp _ ∈ T.carrier
    rw [add]
    exact hn
  have sub : exp ⁻¹' interior T.carrier ⊆ interior (logs T) :=
    interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage continuous_exp)
  refine unique_shift (x:=log x) (log_pos hq) (logs_measurable _) cov
    (by rw [volume_logs,fund.length]) (sub ?_) (sub ?_)
  · simpa only [Set.mem_preimage,exp_log xp] using hx
  · rw [Set.mem_preimage,add,exp_log xp]
    exact hk

#print axioms unique_shift
#print axioms interior_unique
end OrbArithmetic.Peak
