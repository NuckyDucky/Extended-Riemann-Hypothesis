import Measurement31

/-! A deleted pole can be inferred from the zero of a nonconstant affine filter.
A radial solution to the cosine equation still needs a phase check. -/
noncomputable section
namespace SuperZeta.UnitGrid31
open Metric MellinRootPeeling MellinFilter31 QuartetShiftContinuation

def spiral (z : ℂ) := (Complex.exp (-2 * Complex.I * Complex.log z))⁻¹

def genuine (q : ℂ) : Prop :=
  let z := Radial31.decode ‖q‖
  0 ≤ z.re ∧ 0 < z.im ∧ Complex.cos z ^ 2 - z ^ 2 = 0 ∧ q = spiral z

theorem spiral_upper (j : ℕ) : spiral (upper j) = site j := by
  simp [spiral,site,node,shiftRate]

theorem radial_site (j : ℕ) : Radial31.decode ‖site j‖ = upper j :=
  Radial31.decode_node j

theorem upper_cosine (j : ℕ) : Complex.cos (upper j) ^ 2 - upper j ^ 2 = 0 := by
  apply (RootBounds.determinant_root_iff_indexed_square UnitSpectrum.dottie_spec
    UnitSpectrum.levelHeight_spec (upper j)).mpr
  exact ⟨.inr (.inl j), rfl⟩

theorem genuine_iff (q : ℂ) : genuine q ↔ ∃ j, q = site j := by
  constructor
  · let z := Radial31.decode ‖q‖
    rintro ⟨hx,ht,hc,hq⟩
    obtain ⟨n,hn,he,hcoord⟩ := RootBounds.upper_right_root (z := z) hc hx ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hy : z.im = UnitSpectrum.levelHeight k :=
      QuartetRadius.level_strictMonoOn.injOn ht (UnitSpectrum.levelHeight_spec k).1
        (he.trans (by simpa using (UnitSpectrum.levelHeight_spec k).2.symm))
    have hu : z = upper k := hcoord.trans (congrArg RootBounds.u hy)
    exact ⟨k,hq.trans ((congrArg spiral hu).trans (spiral_upper k))⟩
  · rintro ⟨j,rfl⟩
    unfold genuine
    rw [radial_site]
    exact ⟨(upper_re_pos j).le,(UnitSpectrum.levelHeight_spec j).1,upper_cosine j,
      (spiral_upper j).symm⟩

theorem false_twin (j : ℕ) :
    Radial31.decode ‖-site j‖ = upper j ∧ ¬ genuine (-site j) := by
  have he : Radial31.decode ‖-site j‖ = upper j := by rw [norm_neg,radial_site]
  refine ⟨he,?_⟩
  intro hg
  have h := hg.2.2.2
  rw [he,spiral_upper] at h
  have hn : site j ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  apply hn
  linear_combination (-1/2 : ℂ) * h

def zeroFromLine (D : ℂ → ℂ) : ℂ := -D 0 / (D 1 - D 0)

def hiddenSite (Y : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  zeroFromLine (estimatedFilter Y a b c d)

def hiddenRoot (Y : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  Radial31.decode ‖hiddenSite Y a b c d‖

theorem line_zero_iff {A : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hβ : β ≠ 0) (q : ℂ) : zeroFromLine A = q ↔ A q = 0 := by
  simp only [zeroFromLine,hA,mul_zero,add_zero,mul_one,add_sub_cancel_left]
  rw [div_eq_iff hβ]
  constructor
  · intro e
    linear_combination -e
  · intro e
    linear_combination -e

theorem missing_recovery {Y A B : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hβ : β ≠ 0) (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j l n m : ℕ} {a b c d : ℝ}
    (hi : Annulus i a) (hk : Annulus k b) (hs : Sole A i k j)
    (hl : Annulus l c) (hn : Annulus n d) (ht : Sole A l n m) (hne : j ≠ m) :
    (genuine (hiddenSite Y a b c d) ↔ ∃ t, A (site t) = 0) ∧
    ∀ t, A (site t) = 0 → hiddenSite Y a b c d = site t ∧ hiddenRoot Y a b c d = upper t := by
  have he := affine_recovery hA hb hy hi hk hs hl hn ht hne
  have hz (q : ℂ) : hiddenSite Y a b c d = q ↔ A q = 0 := by
    rw [hiddenSite,he,line_zero_iff hA hβ]
  constructor
  · rw [genuine_iff]
    exact exists_congr fun t => hz (site t)
  · intro t h
    have hq := (hz _).mpr h
    exact ⟨hq, by rw [hiddenRoot,hq,radial_site]⟩

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.spiral_upper
#print axioms SuperZeta.UnitGrid31.radial_site
#print axioms SuperZeta.UnitGrid31.upper_cosine
#print axioms SuperZeta.UnitGrid31.genuine_iff
#print axioms SuperZeta.UnitGrid31.false_twin
#print axioms SuperZeta.UnitGrid31.line_zero_iff
#print axioms SuperZeta.UnitGrid31.missing_recovery
