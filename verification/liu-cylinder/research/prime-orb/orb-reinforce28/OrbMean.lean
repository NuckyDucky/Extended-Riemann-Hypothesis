module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Data.Finset.NAry

/-! ## Width of a finite observation set

Separate the purely ordered calculation from the Gaussian normalization.
Nonnegative dilations work with any measure. The signed and affine laws
use the symmetries and first moment of the standard Gaussian.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Mean
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

def support (s : Finset E) (g : E) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪g,x⟫) else 0

def value (μ : Measure E) (C : ℝ) (s : Finset E) : ℝ :=
  C * ∫ g, support s g ∂μ

theorem dilate (μ : Measure E) (C : ℝ) (s : Finset E) [DecidableEq E]
    {a : ℝ} (ha : 0 ≤ a) :
    value μ C (s.image (a • ·)) = a * value μ C s := by
  have step : support (s.image (a • ·)) = fun g => a * support s g := by
    funext g
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [support]
    rw [support, support, dite_eq_left hs, dite_eq_left (hs.image _), Finset.sup'_image,
      Finset.mul₀_sup' ha]
    simp only [Function.comp_def,real_inner_smul_right]
  unfold value
  rw [step, integral_const_mul, mul_left_comm]

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem projection (x : E) : Integrable (fun g => ⟪g,x⟫) (stdGaussian E) := by
  have eq : (fun g => ⟪g,x⟫) = (fun g => ⟪x,g⟫) := funext fun g => real_inner_comm _ _
  rw [eq]
  exact IsGaussian.integrable_dual _ (InnerProductSpace.toDual ℝ _ x)

theorem integrable (s : Finset E) : Integrable (support s) (stdGaussian E) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support (∅ : Finset E) = fun _ => 0 from funext fun _ => by simp [support]]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    rw [show support {x} = fun g => ⟪g,x⟫ from funext fun g => by simp [support]]
    exact projection x
  | cons x s h hs ih =>
    have eq : support (Finset.cons x s h) = fun g => max ⟪g,x⟫ (support s g) := by
      funext g
      rw [Finset.cons_eq_insert,support,dite_eq_left (Finset.insert_nonempty ..),
        Finset.sup'_insert hs,support,dite_eq_left hs]
    rw [eq]
    exact (projection x).sup ih

variable [DecidableEq E]

/-- Minkowski addition costs additively even if different pairs collide. -/
theorem minkowski (C : ℝ) {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty) :
    value (stdGaussian E) C (Finset.image₂ (· + ·) s t) =
      value (stdGaussian E) C s + value (stdGaussian E) C t := by
  have h : (Finset.image₂ (· + ·) s t).Nonempty := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨y,hy⟩ := ht
    exact ⟨_,Finset.mem_image₂_of_mem hx hy⟩
  have eq : support (Finset.image₂ (· + ·) s t) = fun g => support s g + support t g := by
    funext g
    simp only [support,dite_eq_left h,dite_eq_left hs,dite_eq_left ht,Finset.sup'_image₂_left,
      inner_add_right,← Finset.add_sup',← Finset.sup'_add]
  unfold value
  rw [eq, integral_add (integrable s) (integrable t), mul_add]

theorem translate (C : ℝ) (s : Finset E) (z : E) :
    value (stdGaussian E) C (s.image (· + z)) = value (stdGaussian E) C s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have eq : support (s.image (· + z)) = fun g => support s g + ⟪g,z⟫ := by
    funext g
    rw [support,dite_eq_left (hs.image _),Finset.sup'_image,support,dite_eq_left hs,Finset.sup'_add]
    simp only [Function.comp_def,inner_add_right]
  have zero : ∫ g, ⟪g,z⟫ ∂stdGaussian E = 0 := by
    have f : (fun g => ⟪g,z⟫) = (fun g => ⟪z,g⟫) := funext fun g => real_inner_comm _ _
    rw [f]
    exact integral_strongDual_stdGaussian (InnerProductSpace.toDual ℝ _ z)
  unfold value
  rw [eq, integral_add (integrable s) (projection z),zero,add_zero]

theorem rotate (C : ℝ) (s : Finset E) (u : E ≃ₗᵢ[ℝ] E) :
    value (stdGaussian E) C (s.image u) = value (stdGaussian E) C s := by
  have eq : support (s.image u) = fun g => support s (u.symm g) := by
    funext g
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [support]
    rw [support,dite_eq_left (hs.image _),Finset.sup'_image,support,dite_eq_left hs]
    have line : (fun x => ⟪g,x⟫) ∘ u = fun x => ⟪u.symm g,x⟫ := by
      funext x
      simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using
        (u.inner_map_map (u.symm g) x)
    rw [line]
  unfold value
  rw [eq, ← integral_map (φ := u.symm) (f := support s) (by fun_prop)
      (by rw [stdGaussian_map]; exact (integrable s).aestronglyMeasurable), stdGaussian_map]

theorem signed (C : ℝ) (s : Finset E) (a : ℝ) :
    value (stdGaussian E) C (s.image (a • ·)) = |a| * value (stdGaussian E) C s := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    exact dilate _ _ _ h
  · let u : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have eq : (s.image u).image ((-a) • ·) = s.image (a • ·) := by
      rw [Finset.image_image]
      have f : (fun x => -a • x) ∘ u = fun x => a • x := by
        funext x
        change -a • -x = a • x
        rw [neg_smul,smul_neg,neg_neg]
      rw [f]
    rw [abs_of_nonpos h, ← eq,dilate _ _ _ (neg_nonneg.mpr h),rotate]

theorem affine (C : ℝ) (s : Finset E) (a : ℝ) (u : E ≃ₗᵢ[ℝ] E) (z : E) :
    value (stdGaussian E) C (s.image fun x => a • u x + z) =
      |a| * value (stdGaussian E) C s := by
  have eq : (s.image fun x => a • u x + z) =
      ((s.image u).image (a • ·)).image (· + z) := by
    rw [Finset.image_image,Finset.image_image]
    rfl
  rw [eq,translate,signed,rotate]

#print axioms dilate
#print axioms minkowski
#print axioms translate
#print axioms rotate
#print axioms signed
#print axioms affine
end PrimeOrb.Mean
