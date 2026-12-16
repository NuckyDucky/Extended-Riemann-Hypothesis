import DottieShadow

/-! A lost direction cannot be inferred from an arbitrarily long record
of the original complex coordinates of fixed states. -/
noncomputable section
namespace FieldTarget.Spire
open Real Set SuperZeta.Dottie

def history (y : ℝ) (z : H × H) : ℕ → ℂ × ℂ :=
  fun n => flatten ((step (param y))^[n] z)

theorem fixed_history {y : ℝ} {z : H × H} (h : step (param y) z = z) :
    history y z = fun _ => flatten z := by
  funext n
  unfold history
  rw [Function.iterate_fixed h]

/-- Even an extra signed j reading in the first slot alone can coincide. -/
theorem indistinguishable {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    ∃ z w : H × H, step (param (height d)) z = z ∧ step (param (height d)) w = w ∧
      history (height d) z = history (height d) w ∧ z.1.imJ = w.1.imJ ∧
      z.2.imJ ≠ w.2.imJ := by
  obtain ⟨r,hr,hy,hpos,h⟩ := at_fold hd he
  let R := √(r^2 - (rise r)^2)
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hh : 0 < height d := by rw [(dottie_fixed_multiplier hd he).2.2]; positivity
  have h₁ := (h 0 R (by simp [R,Real.sq_sqrt hpos.le])).1
  have h₂ := (h 0 (-R) (by simp [R,Real.sq_sqrt hpos.le])).1
  refine ⟨_,_,h₁,h₂,?_,rfl,?_⟩
  · rw [fixed_history h₁,fixed_history h₂]
    rfl
  · change (height d)⁻¹ * R ≠ (height d)⁻¹ * (-R)
    exact ne_of_gt (mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hh))

theorem no_decoder {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) :
    ¬∃ decode : (ℕ → ℂ × ℂ) → ℝ → ℝ, ∀ z, step (param (height d)) z = z →
      decode (history (height d) z) z.1.imJ = z.2.imJ := by
  rintro ⟨f,hf⟩
  obtain ⟨z,w,hz,hw,e,u,h⟩ := indistinguishable hd he
  apply h
  rw [← hf z hz,← hf w hw,e,u]

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.indistinguishable
#print axioms FieldTarget.Spire.no_decoder
