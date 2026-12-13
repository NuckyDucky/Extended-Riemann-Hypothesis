import SpireCalibration
import PaintedMatrixTurn

/-!
# A finite detector on all twelve painted positions

The encoder uses a single complex phase per position. The detector has a
fixed reference and a strict half threshold. It is stable under vanishing
measurement error, simultaneously at all twelve positions.
-/
namespace FieldTarget.PrimePairs.SpireReader

open Filter Topology Spire Finset SuperZeta.Moments
open CylinderBand CylinderBand.Twelve
noncomputable section

def ref : ℂ := clock 12 1 1

theorem clock_normalized {d : ℝ} (hd : 0 < d) :
    clock 12 1 d = ref := by
  unfold ref clock phase SuperZeta.StirlingCorrection.dottieModulusHeight
    SuperZeta.PrimeCylinderMellin.spectral
  dsimp
  congr 1
  push_cast
  field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']

theorem calibrated {u : ℝ} (hu : Neutral u) {w : ℕ → ℂ} {c : ℂ} (hw : Observations w c) :
    Tendsto (reading u w) atTop (𝓝 ref) := by
  have h := reading_limit hu hw
  rwa [clock_normalized (physical hu).2.2.2.2] at h

theorem periodic (k : ℕ) : ref^k = 1 ↔ 12 ∣ k := by
  simpa only [ref, mul_one] using
    (clock_returns (p := 12) (by decide) 1 k (by norm_num : (1:ℝ) ≠ 0))

def response (z : ℂ) (j : Fin 12) : ℂ :=
  (∑ k ∈ range 12, (z * ref^(12-j.val))^k) / 12

theorem response_eq (i j : Fin 12) :
    response (ref^i.val) j = if i = j then 1 else 0 := by
  rw [response, ← pow_add]
  split
  · rename_i h
    rw [(periodic _).mpr (by omega)]
    norm_num
  · rename_i h
    have hd : ref^(i.val + (12-j.val)) ≠ 1 := mt (periodic _).mp (by omega)
    have ha := geom_sum_mul (ref^(i.val + (12-j.val))) 12
    rw [← pow_mul, (periodic _).mpr (dvd_mul_left _ _), sub_self] at ha
    rw [(mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hd),zero_div]

def on (z : ℂ) (j : Fin 12) : Prop := 1 / 2 < (response z j).re

theorem tolerant (i : Fin 12) :
    ∀ᶠ z in 𝓝 (ref^i.val), ∀ j : Fin 12, on z j ↔ i = j := by
  rw [eventually_all]
  intro j
  have hc : Continuous (fun z => (response z j).re) := by unfold response; fun_prop
  by_cases hij : i = j
  · have ht : (1:ℝ)/2 < (response (ref^i.val) j).re := by
      rw [response_eq, ite_eq_left hij]; norm_num
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with z hz
    exact iff_of_true hz hij
  · have ht : (response (ref^i.val) j).re < (1:ℝ)/2 := by
      rw [response_eq, ite_eq_right hij]; norm_num
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with z hz
    exact iff_of_false (not_lt_of_ge (le_of_lt hz)) hij

def slot : Idx ≃ Fin 12 := finProdFinEquiv

def encoded (u : ℝ) (w : ℕ → ℂ) (N : ℕ) (i : Idx) : ℂ :=
  (reading u w N)^(slot i).val

def Correct (v : Idx → ℂ) : Prop := ∀ i j, on (v i) (slot j) ↔ i = j

theorem uniform {u : ℝ} (hu : Neutral u) {w : ℕ → ℂ} {c : ℂ} (hw : Observations w c)
    {e : ℕ → Idx → ℂ} (he : ∀ i, Tendsto (fun N => e N i) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, Correct (fun i => encoded u w N i + e N i) := by
  unfold Correct
  rw [eventually_all]
  intro i
  have h := ((calibrated hu hw).pow (slot i).val).add (he i)
  rw [add_zero] at h
  filter_upwards [h.eventually (tolerant (slot i))] with N hn j
  exact (hn (slot j)).trans slot.injective.eq_iff

theorem finite_decoder {u : ℝ} (hu : Neutral u) {w : ℕ → ℂ} {c : ℂ}
    (hw : Observations w c) :
    ∀ᶠ N in atTop, Correct (encoded u w N) := by
  simpa only [add_zero] using uniform hu hw (e := fun _ _ => 0) (fun _ => tendsto_const_nhds)

end
end FieldTarget.PrimePairs.SpireReader

#print axioms FieldTarget.PrimePairs.SpireReader.clock_normalized
#print axioms FieldTarget.PrimePairs.SpireReader.calibrated
#print axioms FieldTarget.PrimePairs.SpireReader.periodic
#print axioms FieldTarget.PrimePairs.SpireReader.response_eq
#print axioms FieldTarget.PrimePairs.SpireReader.tolerant
#print axioms FieldTarget.PrimePairs.SpireReader.uniform
#print axioms FieldTarget.PrimePairs.SpireReader.finite_decoder
