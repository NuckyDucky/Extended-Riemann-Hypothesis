import OddSelection

/-!
# The residue as the first half-integer reading

I keep a pole as a residue, with the complex variable s as local
coordinate. This is independent of what value an implementation assigns
to a meromorphic function at its pole.
-/
namespace SuperZeta.OddScale
open GaussianSpectralTransfer Filter Topology
noncomputable section
local notation "Qbar" => algebraicClosure ℚ ℂ

def HasHalfResidue (f : ℂ → ℂ) (r : ℂ) : Prop :=
  Tendsto (fun s : ℂ => (s-1/2)*f s) (𝓝[≠] (1/2)) (𝓝 r)

private theorem small :
    Tendsto (fun s : ℂ => s-1/2) (𝓝[≠] (1/2)) (𝓝 0) := by
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (1/2:ℂ)) (𝓝 (1/2:ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using hid.sub_const (1/2:ℂ)

theorem corrected_half : HasHalfResidue corrected (Real.pi : ℂ)⁻¹ := by
  have hj := (Reference.correction_differentiable (by norm_num : (0:ℝ) ≤ 1)
    (s:=(1/2:ℂ)) (by norm_num)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(1/2:ℂ)}ᶜ))
  have h := (Reference.residue_half (by norm_num : (0:ℝ) ≤ 1)).sub (small.mul hj)
  unfold HasHalfResidue
  convert h using 1
  · funext s
    dsimp [corrected,UnitSpectrum.continuation,Reference.continuedExpression]
    ring
  · simp

theorem full_half : HasHalfResidue UnitSpectrum.continuation (Real.pi : ℂ)⁻¹ := by
  have hj := ((Reference.entireCorrection_differentiable (by norm_num : (0:ℝ) ≤ 1))
    (1/2:ℂ)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(1/2:ℂ)}ᶜ))
  have hf := corrected_half
  unfold HasHalfResidue at hf ⊢
  convert hf.add (small.mul hj) using 1
  · funext s
    dsimp [corrected]
    ring
  · simp

/-- The first entry records the residue at 1/2. The remaining entries
record the finite corrected values at 3/2, 5/2, 7/2, and so on. -/
def poleReadings : Option ℕ → ℂ
  | none => (Real.pi : ℂ)⁻¹
  | some n => corrected (arg n)

theorem pole_independent (h : AlgebraicIndependent Qbar readings) :
    AlgebraicIndependent Qbar poleReadings := by
  have ht := (AlgebraicIndependent.iff_transcendental_adjoin_image
    (none : Option ℕ) |>.mp h).2
  have hi : Transcendental (Algebra.adjoin Qbar (readings '' {none}ᶜ))
      (readings none)⁻¹ := by
    intro ha
    exact ht (by simpa only [inv_inv] using ha.inv)
  have he : poleReadings = Function.update readings none (readings none)⁻¹ := by
    funext i
    cases i <;> rfl
  rw [he]
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (none : Option ℕ)]
  constructor
  · have htail : (fun j : {j : Option ℕ // j ≠ none} =>
        Function.update readings none (readings none)⁻¹ j) =
        (fun j : {j : Option ℕ // j ≠ none} => readings j) := by
      funext j
      exact Function.update_of_ne j.prop _ _
    rw [htail]
    exact (AlgebraicIndependent.iff_transcendental_adjoin_image none |>.mp h).1
  · have hr : Function.update readings none (readings none)⁻¹ '' {none}ᶜ =
          readings '' {none}ᶜ := Set.image_congr fun _ hj => Function.update_of_ne hj _ _
    rw [hr,Function.update_self]
    exact hi

theorem pole_selection (h : AlgebraicIndependent Qbar poleReadings) :
    ∃ y : Option ℕ → ℂ, AlgebraicIndependent Qbar y ∧ y none = (Real.pi : ℂ)⁻¹ ∧
      ∀ n : ℕ, y (some n) = fullSample n ∨ y (some n) = correctionSample n := by
  apply choose_from_differences
  convert h using 1
  funext i
  cases i <;> rfl

end
end SuperZeta.OddScale

#print axioms SuperZeta.OddScale.corrected_half
#print axioms SuperZeta.OddScale.full_half
#print axioms SuperZeta.OddScale.pole_independent
#print axioms SuperZeta.OddScale.pole_selection
