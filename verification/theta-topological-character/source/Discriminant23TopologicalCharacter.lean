import Discriminant23FiniteIdeleCharacter
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The actual discriminant-23 character as a continuous adelic character

The chosen divisor map has kernel `idelesUnitOff ∅`.  This already proved
specification supplies an open subgroup inside the kernel of the actual class
character; continuity is derived here, not assumed.  The same character is
unramified at every finite place and satisfies the upstream weight-zero
`IsHeckeOfType` predicate.  Its continuous extension to the full idele product
is trivial on principal ideles and on all rational points in that product.

The finite-place values and the existing Euler coefficients are unchanged.
No CM-type or conjugation compatibility is assumed or asserted.  Connecting
this character to the CM-specific `HeckeChar`/theta interface still requires
the actual field's CM realization and its anticyclotomic identification.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField BigOperators nonZeroDivisors
open NumberField IsDedekindDomain ClassFieldTheory
open IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField.Units DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)

/-- The accepted chosen divisor retains its exact upstream kernel. -/
theorem discriminant23FiniteIdeleDivisor_ker :
    discriminant23FiniteIdeleDivisor.ker = idelesUnitOff (∅ : Set (FinPlace F23)) :=
  (exists_idele_divisor_hom (K := F23)).choose_spec.2.1

/-- Integral finite ideles act trivially through the actual ideal class. -/
theorem discriminant23FiniteIdeleCharacter_units_le_ker :
    idelesUnitOff (∅ : Set (FinPlace F23)) ≤ discriminant23FiniteIdeleCharacter.ker := by
  intro a ha
  have hd : discriminant23FiniteIdeleDivisor a = 1 := by
    change a ∈ discriminant23FiniteIdeleDivisor.ker
    rw [discriminant23FiniteIdeleDivisor_ker]
    exact ha
  change discriminant23CircleCharacter
    (ClassGroup.mk F23 (discriminant23FiniteIdeleDivisor a)) = 1
  rw [hd, map_one, map_one]

/-- Openness is supplied by the actual integral-ideles subgroup. -/
theorem discriminant23FiniteIdeleCharacter_ker_isOpen :
    discriminant23FiniteIdeleCharacter.ker.IsOpen :=
  Subgroup.isOpen_mono discriminant23FiniteIdeleCharacter_units_le_ker
    (isOpen_idelesUnitOff (∅ : Set (FinPlace F23)))

/-- The original class character is locally constant on finite ideles. -/
theorem discriminant23FiniteIdeleCharacter_isLocallyConstant :
    IsLocallyConstant discriminant23FiniteIdeleCharacter := by
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro a
  have h : IsOpen {b : (𝔸f F23)ˣ |
      discriminant23FiniteIdeleCharacter (b / a) = 1} :=
    discriminant23FiniteIdeleCharacter_ker_isOpen.preimage (continuous_id.div_const a)
  -- The quotient fiber and the singleton fiber agree by group cancellation.
  -- Use an explicit set equality: the generic div_eq_one simp rule does not
  -- rewrite the quotient equality in Circle on the pinned Mathlib.
  have hfiber :
      {b : (𝔸f F23)ˣ |
        discriminant23FiniteIdeleCharacter (b / a) = 1} =
      {b : (𝔸f F23)ˣ |
        discriminant23FiniteIdeleCharacter b = discriminant23FiniteIdeleCharacter a} := by
    ext b
    simp only [Set.mem_ofPred_eq, map_div]
    constructor
    · intro hb
      have hm := congrArg
        (fun z : Circle => z * discriminant23FiniteIdeleCharacter a) hb
      simpa only [div_mul_cancel, one_mul] using hm
    · intro hb
      rw [hb, div_self']
  change IsOpen {b : (𝔸f F23)ˣ |
    discriminant23FiniteIdeleCharacter b = discriminant23FiniteIdeleCharacter a}
  rw [← hfiber]
  exact h

theorem discriminant23FiniteIdeleCharacter_continuous :
    Continuous discriminant23FiniteIdeleCharacter :=
  discriminant23FiniteIdeleCharacter_isLocallyConstant.continuous

/-- The same finite-idele character, with its derived continuity proof. -/
def discriminant23ContinuousFiniteIdeleCharacter : (𝔸f F23)ˣ →ₜ* Circle :=
  ⟨discriminant23FiniteIdeleCharacter, discriminant23FiniteIdeleCharacter_continuous⟩

/-- The units-valued finite part expected by the upstream Hecke-L interface. -/
def discriminant23FiniteIdeleUnitCharacter : (𝔸f F23)ˣ →* ℂˣ :=
  Circle.toUnits.comp discriminant23FiniteIdeleCharacter

theorem discriminant23FiniteIdeleUnitCharacter_coe (a : (𝔸f F23)ˣ) :
    (discriminant23FiniteIdeleUnitCharacter a : ℂ) =
      (discriminant23FiniteIdeleCharacter a : ℂ) := rfl

theorem discriminant23FiniteIdeleUnitCharacter_principal (x : F23ˣ) :
    discriminant23FiniteIdeleUnitCharacter (principalIdele x) = 1 := by
  change Circle.toUnits (discriminant23FiniteIdeleCharacter (principalIdele x)) = 1
  rw [discriminant23FiniteIdeleCharacter_principal, map_one]

theorem discriminant23FiniteIdeleUnitCharacter_ker_isOpen :
    discriminant23FiniteIdeleUnitCharacter.ker.IsOpen := by
  have hle : discriminant23FiniteIdeleCharacter.ker ≤
      discriminant23FiniteIdeleUnitCharacter.ker := by
    intro a ha
    change Circle.toUnits (discriminant23FiniteIdeleCharacter a) = 1
    change discriminant23FiniteIdeleCharacter a = 1 at ha
    rw [ha, map_one]
  exact Subgroup.isOpen_mono hle discriminant23FiniteIdeleCharacter_ker_isOpen

/-- The original character satisfies the actual upstream predicate at weight zero. -/
theorem discriminant23FiniteIdeleUnitCharacter_isHeckeOfType_zero :
    IsHeckeOfType discriminant23FiniteIdeleUnitCharacter (fun _ ↦ (0 : ℤ)) := by
  refine ⟨discriminant23FiniteIdeleUnitCharacter_ker_isOpen, ?_⟩
  intro x
  simp [discriminant23FiniteIdeleUnitCharacter_principal]

/-- Every finite place is unramified, using its actual local-unit condition. -/
theorem discriminant23FiniteIdeleUnitCharacter_unramified (v : FinPlace F23) :
    CharUnramifiedAt discriminant23FiniteIdeleUnitCharacter v := by
  intro u hu
  have h : discriminant23FiniteIdeleCharacter (locIdele v u) = 1 :=
    discriminant23FiniteIdeleCharacter_units_le_ker
      (locIdele_mem_idelesUnitOff (S := (∅ : Set (FinPlace F23))) hu)
  change Circle.toUnits (discriminant23FiniteIdeleCharacter (locIdele v u)) = 1
  rw [h, map_one]

/-- Upstream's unramified coefficient is the project's original prime coefficient. -/
theorem discriminant23_heckeCoeff_eq_classWeight (v : FinPlace F23) :
    heckeCoeff discriminant23FiniteIdeleUnitCharacter ∅ v =
      discriminant23ClassWeight 1 v.asIdeal := by
  simpa [heckeCoeff, discriminant23FiniteIdeleUnitCharacter_coe] using
    (discriminant23ClassWeight_prime_eq_finiteIdeleCharacter 1 v).symm

/-- This topological realization retains the already proved Euler product. -/
theorem discriminant23ClassSeries_hasProd_unitCharacter (k : ℕ)
    {w : ℂ} (hw : 1 < w.re) :
    HasProd
      (fun v : FinPlace F23 ↦
        (1 - (discriminant23FiniteIdeleUnitCharacter (locIdele v (uniformizer v)) : ℂ) ^ k *
          (v.asIdeal.absNorm : ℂ) ^ (-w))⁻¹)
      (discriminant23ClassSeries k w) := by
  simpa only [discriminant23FiniteIdeleUnitCharacter_coe] using
    discriminant23ClassSeries_hasProd_finiteIdeleCharacter k hw

/-- The finite projection of the exact upstream full-idele product. -/
def discriminant23FullIdeleFiniteProjection : (𝔸 F23)ˣ →* (𝔸f F23)ˣ :=
  Units.map (MonoidHom.snd (InfinitePlace F23 → ℂ) (𝔸f F23))

theorem discriminant23FullIdeleFiniteProjection_continuous :
    Continuous discriminant23FullIdeleFiniteProjection :=
  continuous_snd.units_map (MonoidHom.snd (InfinitePlace F23 → ℂ) (𝔸f F23))

theorem discriminant23FullIdeleFiniteProjection_finIncl (a : (𝔸f F23)ˣ) :
    discriminant23FullIdeleFiniteProjection (finIdeleIncl a) = a := Units.ext rfl

theorem discriminant23FullIdeleFiniteProjection_principal (x : F23ˣ) :
    discriminant23FullIdeleFiniteProjection (Units.map toAdele.toMonoidHom x) =
      principalIdele x := Units.ext rfl

/-- The actual character extended continuously with trivial infinite component. -/
def discriminant23ContinuousFullIdeleCharacter : (𝔸 F23)ˣ →ₜ* Circle :=
  ⟨discriminant23FiniteIdeleCharacter.comp discriminant23FullIdeleFiniteProjection,
    discriminant23FiniteIdeleCharacter_continuous.comp
      discriminant23FullIdeleFiniteProjection_continuous⟩

theorem discriminant23ContinuousFullIdeleCharacter_finIncl (a : (𝔸f F23)ˣ) :
    discriminant23ContinuousFullIdeleCharacter (finIdeleIncl a) =
      discriminant23FiniteIdeleCharacter a := by
  change discriminant23FiniteIdeleCharacter
    (discriminant23FullIdeleFiniteProjection (finIdeleIncl a)) = _
  rw [discriminant23FullIdeleFiniteProjection_finIncl]

theorem discriminant23ContinuousFullIdeleCharacter_principal (x : F23ˣ) :
    discriminant23ContinuousFullIdeleCharacter (Units.map toAdele.toMonoidHom x) = 1 := by
  change discriminant23FiniteIdeleCharacter
    (discriminant23FullIdeleFiniteProjection (Units.map toAdele.toMonoidHom x)) = 1
  rw [discriminant23FullIdeleFiniteProjection_principal,
    discriminant23FiniteIdeleCharacter_principal]

/-- The exact rational-point condition used by the upstream full-idele interface. -/
theorem discriminant23ContinuousFullIdeleCharacter_trivialOnRat
    (x : (𝔸 F23)ˣ) (hx : (x : 𝔸 F23) ∈ toAdele.range) :
    discriminant23ContinuousFullIdeleCharacter x = 1 := by
  obtain ⟨y, hy⟩ := hx
  have hy0 : y ≠ 0 := by
    intro h
    apply x.ne_zero
    simpa only [h, map_zero] using hy.symm
  let u : F23ˣ := Units.mk0 y hy0
  have hu : Units.map toAdele.toMonoidHom u = x := by
    apply Units.ext
    exact hy
  rw [← hu]
  exact discriminant23ContinuousFullIdeleCharacter_principal u

theorem discriminant23ContinuousFullIdeleCharacter_cube (x : (𝔸 F23)ˣ) :
    discriminant23ContinuousFullIdeleCharacter x ^ 3 = 1 :=
  discriminant23FiniteIdeleCharacter_cube (discriminant23FullIdeleFiniteProjection x)

theorem discriminant23ContinuousFullIdeleCharacter_atUnif (v : FinPlace F23) :
    discriminant23ContinuousFullIdeleCharacter (locFullIdele v (uniformizer v)) =
      discriminant23CircleCharacter
        (ClassGroup.mk F23 (finitePrimeFractionalIdeal v)) := by
  change discriminant23ContinuousFullIdeleCharacter
    (finIdeleIncl (locIdele v (uniformizer v))) = _
  rw [discriminant23ContinuousFullIdeleCharacter_finIncl,
    discriminant23FiniteIdeleCharacter_atUnif]

end FieldTarget

end
