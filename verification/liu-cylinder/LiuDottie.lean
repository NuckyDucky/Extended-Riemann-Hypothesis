import LiuCylinder

/-! Translate the project's marked height to the phase of the Gaussian formula.
The spectral height belongs to w = 2s. L is the log-prime scale, independent of that height. -/
noncomputable section
namespace FieldTarget.LiuDottie
open SuperZeta.StirlingCorrection
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem turns {x y : ℝ} (hy : 0 < y) (hd : step x y ≠ 0)
    {s : ℂ} (hs : (2*s).im = height x y) (c L u : ℝ) :
    Real.cos (phase c L (u + step x y) (2*s)).im = Real.cos (phase c L u (2*s)).im ∧
    Real.cos (phase c L (u + step x y / 2) (2*s)).im = -Real.cos (phase c L u (2*s)).im := by
  have h := winding hy hd
  rw [change,change,hs,h,← mul_div_assoc,h,Real.cos_sub_two_pi,
    show 2*Real.pi / 2 = Real.pi by ring,Real.cos_sub_pi]
  exact ⟨rfl,rfl⟩

/-- At the shifted disk centre a full marked step leaves a definite correction. -/
theorem centre {x y : ℝ} (hy : 0 < y) (hd : step x y ≠ 0)
    {s : ℂ} (hs : (2*s).im = height x y - 1/512) (c L u : ℝ) :
    (phase c L (u + step x y) (2*s)).im =
      (phase c L u (2*s)).im - 2*Real.pi + step x y / 512 := by
  rw [change,hs,sub_mul,winding hy hd]
  ring

theorem grid {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hp : 0 < s.re) (hz : LiuGrid.field K s = 0)
    {x y : ℝ} (hy : 0 < y) (hd : step x y ≠ 0) (hs : (2*s).im = height x y)
    (c L u : ℝ) :
    f (2*s) = 0 ∧
    Real.cos (phase c L (u + step x y / 2) (2*s)).im = -Real.cos (phase c L u (2*s)).im :=
  ⟨(LiuGrid.zeros hf hp).mp hz,(turns hy hd hs c L u).2⟩

open private sample from LiuGaussian

/-- The half-step need not be a mesh point. An admissible mesh point reverses
the cosine up to the stated error, even with an arbitrary residue argument. -/
theorem mesh {x y : ℝ} (hy : 0 < y) (hd : 0 < step x y)
    {s : ℂ} (hs : (2*s).im = height x y)
    {δ L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (room : u + step x y / 2 + 1/L ≤ δ*L)
    (c α : ℝ) :
    ∃ i : ℕ, (i:ℝ)/L ≤ δ*L ∧
      |Real.cos ((phase c L ((i:ℝ)/L) (2*s)).im + α) +
        Real.cos ((phase c L u (2*s)).im + α)| ≤ |height x y| / L := by
  let v := u + step x y / 2
  have hv : 0 ≤ v := by unfold v; positivity
  obtain ⟨i,hlo,hhi⟩ := sample hL hv (show 1 ≤ 1/L * L by rw [div_mul_cancel₀ _ hL.ne'])
  let t := (i:ℝ)/L
  have he : |t-v| ≤ 1/L := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    exact sub_le_iff_le_add'.mpr hhi
  have hc : Real.cos ((phase c L v (2*s)).im + α) =
      -Real.cos ((phase c L u (2*s)).im + α) := by
    unfold v
    rw [change,hs, ← mul_div_assoc,winding hy hd.ne',
        show 2 * Real.pi / 2 = Real.pi by ring,sub_add_eq_add_sub,Real.cos_sub_pi]
  refine ⟨i,hhi.trans room,?_⟩
  calc
    _ = |Real.cos ((phase c L t (2*s)).im + α) -
         Real.cos ((phase c L v (2*s)).im + α)| := by rw [hc,sub_neg_eq_add]
    _ ≤ |((phase c L t (2*s)).im + α) - ((phase c L v (2*s)).im + α)| :=
         Real.abs_cos_sub_cos_le _ _
    _ = |height x y| * |t-v| := by
      have ht : (phase c L t (2*s)).im = (phase c L v (2*s)).im - height x y * (t-v) := by
        simpa only [hs,
          show v + (t-v) = t by ring] using change c L v (t-v) (2*s)
      rw [ht,show ∀ a h : ℝ, a - h + α - (a+α) = -h by intros; ring,abs_neg,abs_mul]
    _ ≤ |height x y| / L := by
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left he (abs_nonneg (height x y))

end FieldTarget.LiuDottie
#print axioms FieldTarget.LiuDottie.mesh

#print axioms FieldTarget.LiuDottie.turns
#print axioms FieldTarget.LiuDottie.centre
#print axioms FieldTarget.LiuDottie.grid
