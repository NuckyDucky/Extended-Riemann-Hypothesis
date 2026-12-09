import New.Endgame.OneSidedCriterion

namespace ERH.ExternalResearch.Holtz

open Filter Set Real

/-- Apply the compact one-sided long-window theorem to the two actual
prime-power remainders. The auxiliary scale can be selected with a one-sided
error, rather than separate absolute estimates for the two remainders. -/
theorem compact_auxiliary_scale_exists (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hM : M.Coprime d) :
    ∀ᶠ t : ℝ in atTop, ∀ c ∈ Icc 0 (Real.exp t),
      ∃ u ∈ Icc t (t ^ 2), ∀ x : ℝ,
        primeError d M x ≤
          (primeError d M x - primeError d M (Real.exp u) +
            c * primeError d 1 (Real.exp u)) + Real.exp (-t) := by
  have hQ := isPolar_primeError (d := d) (M := M) hd hM
  have h1 := isPolar_primeError (d := d) (M := 1) hd (by simp)
  filter_upwards [hQ.exists_window_sub_mul_le h1] with t ht
  intro c hc
  obtain ⟨u, hu, he⟩ := ht c hc
  refine ⟨u, hu, ?_⟩
  intro x
  change primeError d M (Real.exp u) - c * primeError d 1 (Real.exp u) ≤
    Real.exp (-t) at he
  linarith

end ERH.ExternalResearch.Holtz

#print axioms ERH.ExternalResearch.Holtz.compact_auxiliary_scale_exists
