import GrantTwoScale
import Statements
import TwoScalePrimeWeights
import SexticContributionAudit
import SexticRootWindow
import DedekindCyclotomicRightInput
import LiuThetaJetDeterminant

namespace SuperZetaResearch.Discriminant23SplitMass

noncomputable section
open FieldTarget ArtinPrimitiveRootsConjecture Filter PrimeHorn.Triples
open scoped Matrix

/-- The archived Dirichlet proof also inhabits Grant's published terminal
type on the field pin. Mathlib supplies nonvanishing on and beyond Re(s)=1. -/
theorem linked_dirichlet_right : DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs hpole
  by_cases hi : s.re < 1
  · intro hz
    exact (ne_of_gt hs) (publishedDirichletOnFieldPin N χ s (by linarith) hi hz)
  · exact χ.LFunction_ne_zero_of_one_le_re hpole (le_of_not_gt hi)

/-- The terminal right-half-plane statement in Grant's project supplies exactly
the Dirichlet input for our cyclotomic descent, including the quadratic base. -/
theorem abelian_subfield_of_grant (h : DirichletLNonvanishingRightOfHalf)
    (N : ℕ) [NeZero N] (K : Type*) [Field K] [NumberField K]
    (ι : K →ₐ[ℚ] CyclotomicField N ℚ) : DedekindZetaRH K :=
  dedekindZetaRH_of_cyclotomic_embedding_of_dirichlet_right N K ι (h N)

/-- Changing both coordinate systems transports the lower and upper estimates
to the identical Gram matrix of the same selected columns. -/
theorem painted_collective_comparison {R m n k : Type*} [NormedCommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (U L : Matrix m m R) (V K : Matrix n n R) (hU : L*U = 1) (hV : K*V = 1)
    (H : Matrix m n R) (X : Matrix m k R) (Y : Matrix n k R)
    (d rows height gain loss index : ℝ) (hr : 0 < rows) (hd : rows ≤ d) (hh : 0 ≤ height)
    (lower : d * (height - 3*loss) ≤ Real.log ‖(X.transpose * H * Y).det‖ + 2*index)
    (upper : Real.log ‖((U*X).transpose * (L.transpose * H * K) * (V*Y)).det‖ ≤
      rows * (height - gain + loss)) :
    gain ≤ loss + (3*d*loss + 2*index) / rows := by
  rw [LiuComparison.theta_paired_gram_transport U L V K hU hV H X Y] at upper
  exact GrantTwoScale.collective_scalar_comparison d rows height gain loss index hr hd hh
    (lower.trans (add_le_add upper le_rfl))

/-- Varying Grant's strict scale q and loss ε on the *actual sextic*
endpoint difference is equivalent to the archive's cofinal criterion. -/
def CofinalReducedScaleDrop : Prop :=
  ∀ q ε : ℝ, 1/2 < q → q < 1 → 0 < ε → ε < q/100 →
    ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, ∀ u ∈ Set.Icc U ((1+δ)*U),
      classPrimeCutoffPotential (Real.exp u) - classPrimeCutoffPotential (2*Real.exp u) ≤
        C * Real.exp ((5*ε-q/2)*u)

theorem cofinalReducedScaleDrop_iff_cutoff :
    CofinalReducedScaleDrop ↔ CofinalClassCutoffDropBound := by
  constructor
  · intro h κ hκ
    let β := 1/2 + min κ (1/4 : ℝ)
    have hb : 1/2 < β := by dsimp [β]; linarith [lt_min hκ (by norm_num : (0:ℝ)<1/4)]
    have hb1 : β < 1 := by dsimp [β]; linarith [min_le_right κ (1/4:ℝ)]
    obtain ⟨α, ε, θ, ha, _, ha', he, he', heβ, _, _, _⟩ :=
      GrantTwoScale.fixed_zero_exponents β hb hb1
    have hexp : 5*ε-(2*α)/2 ≤ κ-1/2 := by
      dsimp [β] at heβ
      linarith [min_le_left κ (1/4 : ℝ)]
    obtain ⟨δ, hd, C, hc, hw⟩ := h (2*α) ε (by linarith) (by linarith) he he'
    refine ⟨δ, hd, C, hc, fun U₀ ↦ ?_⟩
    obtain ⟨U, hU, hu⟩ := hw (max U₀ 0)
    refine ⟨U, (le_max_left _ _).trans hU, fun u hmem ↦ (hu u hmem).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp
      (((le_max_right U₀ 0).trans hU).trans hmem.1))) hc.le
  · intro h q ε _ hq he _
    have hκ : 0 < (1-q)/2+5*ε := by linarith
    simpa only [show (1-q)/2+5*ε-1/2 = 5*ε-q/2 by ring] using h _ hκ

theorem sexticRH_of_reducedScaleDrop (h : CofinalReducedScaleDrop) :
    DedekindZetaRH Discriminant23GaloisField :=
  discriminant23RH_of_mod23_and_cutoff_drop
    ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
    (cofinalReducedScaleDrop_iff_cutoff.mp h)

/-- A one-sided estimate at the upper endpoint combines with a signed
estimate of the complementary change on cofinal sextic windows. The starting
value of Grant's remainder is retained inside that change. -/
theorem sexticRH_of_two_scale_comparison (d M : ℕ) [Fact d.Prime] [NeZero M]
    (donor : ∀ q ε : ℝ, 1/2 < q → q < 1 → 0 < ε → ε < q/100 →
      ∀ᶠ x in Filter.atTop, primeError d M x ≤
        (23+1 : ℝ) * M.totient * x^(5*ε-q/2) + x^(-(10^6 : ℝ)))
    (comp : ∀ q ε : ℝ, 1/2 < q → q < 1 → 0 < ε → ε < q/100 →
      ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, ∀ u ∈ Set.Icc U ((1+δ)*U),
        complementaryChange d M (Real.exp u) ≤ C * Real.exp ((5*ε-q/2)*u)) :
    DedekindZetaRH Discriminant23GaloisField := by
  apply sexticRH_of_reducedScaleDrop
  intro q ε hlo hhi he hε
  obtain ⟨A, ha, t, grant⟩ := sharp_error_at_doubled_cutoff (by positivity)
    (by linarith : -(10^6 : ℝ) ≤ 5*ε-q/2) (donor q ε hlo hhi he hε)
  obtain ⟨δ, hd, C, hc, sextic⟩ := comp q ε hlo hhi he hε
  refine ⟨δ, hd, A+C, add_pos ha hc, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, win⟩ := sextic (max U₀ t)
  refine ⟨U, (le_max_left _ _).trans hU, fun u hu ↦ ?_⟩
  rw [class_drop_eq_endpoint_add_complement d M (Real.exp_pos u), add_mul]
  exact add_le_add (grant u (((le_max_right _ _).trans hU).trans hu.1)) (win u hu)

/-- The fixed-zero exponent chosen by Grant gives both chronological sextic
excursions on every sufficiently late window of each fixed positive width. -/
theorem zero_forces_reduced_scale_swings (P : PrimeHorn.PlaceChoices) {w : ℂ}
    (hl : 1/2 < w.re) (hr : w.re < 1)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0) :
    ∃ q ε θ : ℝ, 1/2 < q ∧ q < 1 ∧ 0 < ε ∧ ε < q/100 ∧
      1/2 < θ ∧ 1+6*ε-q/2 < θ ∧ θ < w.re ∧ ∀ δ : ℝ, 0 < δ →
      ∃ t : ℝ, ∀ U ≥ t,
        let V := (1+δ)*U
        let F := windowCount P U V
        let N := ⌈Real.exp V⌉₊
        let cost := Real.exp (θ*U)/(4*(U+2))
        cost < maxExcursion F 1 N ∧ cost < maxExcursion F (-1) N := by
  obtain ⟨α, ε, θ, ha, _, ha', he, he', _, ht, ht', hθ⟩ :=
    GrantTwoScale.fixed_zero_exponents w.re hl hr
  refine ⟨2*α, ε, θ, by linarith, by linarith, he, he', ht, by linarith, hθ, ?_⟩
  intro δ hδ
  simpa only [show 1/2+(θ-1/2) = θ by ring] using
    field_zero_forces_quantified_excursions P (η := θ-1/2) (by linarith) hδ (by linarith) hr hz

/-- At the very same real part used for the cylinder test, both signs survive
projection onto the recovered-root phases. The displayed loss is uniform in
the far endpoint of the window. -/
theorem zero_forces_marked_volume_at_scale {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1)
    (hz : mixedThetaContinuation Discriminant23GaloisField w = 0)
    (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi))) :
    ∃ q ε θ : ℝ, 1/2 < q ∧ q < 1 ∧ 0 < ε ∧ ε < q/100 ∧
      1/2 < θ ∧ 1+6*ε-q/2 < θ ∧ θ < w.re ∧ ∀ δ : ℝ, 0 < δ →
      ∃ t : ℝ, ∀ U ≥ t, Real.exp ((θ-1/2)*U) - 32*Real.pi*|h| * (U+2)*Real.exp (-(1/2:ℝ)*U) <
        PrimeHorn.SexticRotation.markedVolume m δ U := by
  obtain ⟨α, ε, θ, ha, _, ha', he, he', _, ht, ht', hθ⟩ :=
    GrantTwoScale.fixed_zero_exponents w.re hl hr
  refine ⟨2*α, ε, θ, by linarith, by linarith, he, he', ht, by linarith, hθ, ?_⟩
  intro δ hδ
  have hc := class_zero_at_field_zero hl hr hz
  obtain ⟨t, H⟩ := discriminant23_offline_zero_forces_both_prime_areas
    (κ := θ-1/2) (by linarith) (by linarith) hδ (by linarith) hc
  refine ⟨max (max t 0) (Real.log (4*Real.pi)), fun U hu ↦ ?_⟩
  have hu₀ := (le_max_left _ _).trans hu
  have hlarge : 4*Real.pi ≤ Real.exp U := (Real.log_le_iff_le_exp (by positivity)).mp
    ((le_max_right _ _).trans hu)
  have hbound := abs_le.mp (PrimeHorn.SexticRotation.actual_marked_volume_error h m hm δ U hδ.le
    ((le_max_right t 0).trans hu₀) hlarge)
  have harea := H U ((le_max_left t 0).trans hu₀)
  rw [← PrimeHorn.sextic_smaller_volume_eq_prime_area] at harea
  linarith only [hbound.1, harea]

/-- The two rational factors in the Gaussian quartic at the spectral input
w = 2s, using the same level-four character as the ordered quartic chart. -/
theorem gaussian_cofactors_at_spectral_input (s : ℂ) (hs : 1/4 < s.re) (hp : 2*s ≠ 1) :
    riemannZeta (2*s) ≠ 0 ∧
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (2*s) ≠ 0 := by
  have hw : 1/2 < (2*s).re := by rw [two_mul, Complex.add_re]; linarith
  have hz := linked_dirichlet_right 1 (1 : DirichletCharacter ℂ 1) (2*s) hw (Or.inr hp)
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  exact ⟨hz, linked_dirichlet_right 4 _ _ hw (Or.inr hp)⟩

theorem quadratic_base_from_terminal_type : DedekindZetaRH (discriminant23QuadraticSubfield : Type) :=
  abelian_subfield_of_grant linked_dirichlet_right 23 _ discriminant23_cyclotomicEmbedding

end

#print axioms abelian_subfield_of_grant
#print axioms linked_dirichlet_right
#print axioms painted_collective_comparison
#print axioms cofinalReducedScaleDrop_iff_cutoff
#print axioms sexticRH_of_reducedScaleDrop
#print axioms sexticRH_of_two_scale_comparison
#print axioms zero_forces_reduced_scale_swings
#print axioms zero_forces_marked_volume_at_scale
#print axioms gaussian_cofactors_at_spectral_input
#print axioms quadratic_base_from_terminal_type
end SuperZetaResearch.Discriminant23SplitMass
