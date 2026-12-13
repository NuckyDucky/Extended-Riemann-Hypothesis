import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas

namespace FieldTarget.PrimePairs

open Set Metric Filter
open scoped Topology

/-- If each late-start condition holds stably at some width in every
subinterval, then a single width works for all countably many conditions.
The resulting widths are dense. -/
theorem fixed_width_of_local
    (G : ℕ → Set ℝ)
    (localize : ∀ (n : ℕ) (a b : ℝ), 0 < a → a < b → b < 1 →
      ∃ δ ∈ Ioo a b, G n ∈ 𝓝 δ)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1) :
    ∃ δ ∈ Ioo l r, ∀ n : ℕ, δ ∈ G n := by
  let W := fun n : ℕ => interior (G n) ∪ (Icc l r)ᶜ
  have hW : ∀ n : ℕ, IsOpen (W n) :=
    fun n => isOpen_interior.union isClosed_Icc.isOpen_compl
  have dense : ∀ n : ℕ, Dense (W n) := by
    intro n
    rw [Metric.dense_iff]
    intro x R hR
    by_cases hx : x ∈ Icc l r
    · have hxl := hl.trans_le hx.1
      have hxr := hx.2.trans_lt hr
      obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (lt_add_of_pos_right x hR) hxr)
      obtain ⟨δ,hδ,hg⟩ := localize n x b hxl hb (hb'.trans_le (min_le_right _ _))
      refine ⟨δ, ?_, Or.inl (mem_interior_iff_mem_nhds.mpr hg)⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hδ.1)]
      linarith [hδ.2, hb'.trans_le (min_le_left _ _)]
    · exact ⟨x, mem_ball_self hR, Or.inr hx⟩
  obtain ⟨δ,hδ,h⟩ := (dense_iff_inter_open.mp (dense_iInter_of_isOpen_nat hW dense))
    (Ioo l r) isOpen_Ioo (nonempty_Ioo.mpr hlr)
  refine ⟨δ,hδ,fun n => ?_⟩
  have hin : δ ∈ W n := mem_iInter.mp h n
  exact interior_subset (hin.resolve_right fun he => he ⟨hδ.1.le, hδ.2.le⟩)

end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.fixed_width_of_local
