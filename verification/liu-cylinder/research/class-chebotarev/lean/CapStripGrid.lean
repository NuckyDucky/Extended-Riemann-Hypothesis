import GreenGridScale
import RelativeERH

/-!
# Cap versus Blocks: the cap side

`GreenGrid.Pair K J` (GreenGridScale, 2b0a04f2) is the cap: at one J, no band
excess at infinitely many late powers, identity over ℚ and g ≠ 1 over K.
One J buys only the strip Re z > cutoff J (`GreenGrid.clear`). Caps at every
late J buy the whole half-plane Re z > 1/2, proved here.

OPENAI MARKS: `IsContinuation` and the continuation API are OpenAI math
(0a7d702b, Apache-2.0). Tensor geometry: none in this file; `Pair` is only
*supplied* by the tensor obstruction in GreenGridMatrix, not used here.
-/
noncomputable section
namespace ClassChebotarev.CapStrip
open GreenGrid
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem strip_of_pair {J : ℕ} (hJ : 100000 ≤ J) (g : Pair K J)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hz : cutoff J < z.re) : f z ≠ 0 :=
  clear hJ g hf hz

theorem cutoff_small {δ : ℝ} (hδ : 0 < δ) : ∃ J : ℕ, 100000 ≤ J ∧ cutoff J < 1/2 + δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (51/δ)
  refine ⟨max 100000 m, le_max_left _ _, ?_⟩
  have hJ : (m:ℝ) ≤ (max 100000 m : ℕ) := by exact_mod_cast le_max_right _ _
  have hpos : (0:ℝ) < 2*((max 100000 m : ℕ):ℝ)+100 := by positivity
  unfold cutoff
  have : 51/(2*((max 100000 m : ℕ):ℝ)+100) < δ := by
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hδ).mp hm
    nlinarith
  linarith

/-- Caps at every late J give the open half-plane Re z > 1/2. -/
theorem halfplane_of_pairs (h : ∀ J : ℕ, 100000 ≤ J → Pair K J)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hz : 1/2 < z.re) : f z ≠ 0 := by
  obtain ⟨J,hJ,hc⟩ := cutoff_small (show 0 < z.re - 1/2 by linarith)
  exact strip_of_pair hJ (h J hJ) hf (by linarith)

/-- The bridge. `RelativeERH.from_right` turns right-strip nonvanishing for every
`IsContinuation` into `DedekindZetaRH K`. Its reflection to Re < 1/2 is the
`existsContinuation` reflection (OpenAI math). -/
theorem rh_of_halfplane
    (h : ∀ ⦃f : ℂ → ℂ⦄, IsContinuation K f → ∀ ⦃z : ℂ⦄, 1/2 < z.re → f z ≠ 0) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH K :=
  FieldTarget.PrimePairs.RelativeERH.from_right fun _ hf _ hl _ => h hf hl

/-- Caps at every late J give RH for the field. -/
theorem rh_of_pairs (h : ∀ J : ℕ, 100000 ≤ J → Pair K J) :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH K :=
  rh_of_halfplane fun _ hf _ hz => halfplane_of_pairs h hf hz

end ClassChebotarev.CapStrip
end

#print axioms ClassChebotarev.CapStrip.strip_of_pair
#print axioms ClassChebotarev.CapStrip.cutoff_small
#print axioms ClassChebotarev.CapStrip.halfplane_of_pairs
#print axioms ClassChebotarev.CapStrip.rh_of_halfplane
#print axioms ClassChebotarev.CapStrip.rh_of_pairs
