import OddShuffledLimit
import SignedPrimePairSpire

/-!
# Calibrating a twelve-position spire clock from the nonreal spectrum

The physical increment is the log modulus of one phase in a neutral
reciprocal pair. The clock frequency is inferred from an arbitrary
enumeration of the squared nonreal roots with unknown complex scale.
-/
namespace FieldTarget.PrimePairs.SpireReader

open SuperZeta SuperZeta.UnitSpectrum SuperZeta.Moments
open SuperZeta.Dottie SuperZeta.Reciprocal SuperZeta.StirlingCorrection
open Filter Topology Spire
noncomputable section

def Neutral (u : ℝ) : Prop :=
  u ∈ Set.Ioo 0 (Real.pi / 2) ∧
  deriv (scalarReturn (parameter u)) (phasePair u).1 = 1

def pitch (u : ℝ) : ℝ := Real.log ‖(phasePair u).1‖

theorem neutral_exists : Neutral dottie :=
  ⟨dottie_spec.1, (dottie_fixed_multiplier dottie_spec.1 dottie_spec.2).2.1⟩

theorem identify {u : ℝ} (hu : Neutral u) : u = dottie := by
  have hc := Real.cos_pos_of_mem_Ioo (show u ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hu.1.1,Real.pi_pos],hu.1.2⟩)
  have he := hu.2
  rw [centerline_multiplier hc.ne'] at he
  have hs : eccentricity u ^ 2 = 1 := by exact_mod_cast he
  have hp : 0 < eccentricity u := div_pos hu.1.1 hc
  have h : eccentricity u = 1 := by nlinarith
  have hcos := (div_eq_one_iff_eq hc.ne').mp h
  exact existsUnique_dottie.unique ⟨hu.1,hcos⟩ dottie_spec

theorem physical {u : ℝ} (hu : Neutral u) :
    step (parameter u) (phasePair u) = phasePair u ∧
    deriv height u = 0 ∧ deriv (deriv height) u < 0 ∧
    pitch u = Real.sin dottie ∧ 0 < pitch u := by
  rw [identify hu]
  obtain ⟨h,e⟩ := dottie_spec
  have he : eccentricity dottie = 1 := (div_eq_one_iff_eq (e ▸ h.1.ne' : Real.cos dottie ≠ 0)).mpr e
  have ht : pitch dottie = Real.sin dottie := by
    simp [pitch,phasePair,upperLog,Complex.norm_exp,amplitude,he]
    rw [← Complex.ofReal_sin, Complex.ofReal_re]
  exact ⟨(dottie_fixed_multiplier h e).1, (stationary_iff_dottie h).mpr e,
    dottie_curvature_neg h e, ht, ht.symm ▸ Real.sin_pos_of_pos_of_lt_pi h.1
      (by linarith [h.2,Real.pi_pos])⟩

/-- Physical log step u, frequency predicted from the first N observations. -/
def reading (u : ℝ) (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  phase (dottieModulusHeight 12 1
    (Real.sin (readRoot (oneSum w N) (twoSum w N))) / 2) (pitch u)

theorem reading_limit {u : ℝ} (hu : Neutral u) {w : ℕ → ℂ} {c : ℂ}
    (hw : Observations w c) :
    Tendsto (reading u w) atTop (𝓝 (clock 12 1 (pitch u))) := by
  obtain ⟨_,_,_,ht,hp⟩ := physical hu
  have h := (Real.continuous_sin.continuousAt.tendsto.comp (shuffled_limit hw).1)
  change Tendsto (fun N => Real.sin (readRoot (oneSum w N) (twoSum w N))) atTop
    (𝓝 (Real.sin dottie)) at h
  rw [← ht] at h
  have hcont : ContinuousAt (fun d => phase (dottieModulusHeight 12 1 d / 2) (pitch u))
      (pitch u) := by
    unfold phase SuperZeta.PrimeCylinderMellin.spectral dottieModulusHeight
    dsimp
    fun_prop (disch := exact hp.ne')
  exact hcont.tendsto.comp h

end
end FieldTarget.PrimePairs.SpireReader

#print axioms FieldTarget.PrimePairs.SpireReader.neutral_exists
#print axioms FieldTarget.PrimePairs.SpireReader.identify
#print axioms FieldTarget.PrimePairs.SpireReader.physical
#print axioms FieldTarget.PrimePairs.SpireReader.reading_limit
