import LibrarianHelixDesign29
import LibrarianHelixShadow29

namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 4000 in
theorem steiner_ok : verifyPairs steiner 132 2 = true ∧ verifyDense steiner = true := by
  decide +kernel

theorem erasure_plan {ps : List ℕ} (hi : independent ps) (hd : ps.length = 132) :
    Corrects ps 6 0 1 (binaryPlan (family steiner ps.length)) := by
  apply corrects_iff.mpr
  exact design hi (by omega) (by rw [hd]; exact steiner_ok.1) steiner_ok.2

theorem smaller_plan {ps : List ℕ} (hi : independent ps) (hd : 2 ≤ ps.length)
    {table d e s : ℕ} (hle : ps.length ≤ d)
    (h : verifyPairs table d (2*e+s+1) = true) :
    ∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 e s p := by
  apply (common_iff hi (by decide)).mpr
  refine ⟨binaryPlan (family table ps.length),(binary_iff hd _).mpr ?_⟩
  intro i j hij
  rw [count_exact]
  unfold verifyPairs at h
  have hh := allBelow_spec (allBelow_spec h i.val (i.isLt.trans_le hle))
    j.val (j.isLt.trans_le hle)
  exact (of_decide_eq_true hh).resolve_left (fun he => hij (Fin.ext he))

theorem erasure_capacity {ps : List ℕ} (hi : independent ps) (hd : 2 ≤ ps.length) :
    (∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 0 1 p) ↔ ps.length ≤ 132 := by
  constructor
  · rintro ⟨p,h⟩
    exact one_erasure hi h
  · exact fun h => smaller_plan hi hd h steiner_ok.1

theorem error_lower {ps : List ℕ} (hi : independent ps) (hd : 2 ≤ ps.length)
    (hle : ps.length ≤ 22) :
    ∃ p : Fin 12 → Fin ps.length → ℕ, Corrects ps 6 1 0 p :=
  smaller_plan hi hd hle paley_ok.1

#print axioms steiner_ok
#print axioms erasure_plan
#print axioms smaller_plan
#print axioms erasure_capacity
#print axioms error_lower
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
