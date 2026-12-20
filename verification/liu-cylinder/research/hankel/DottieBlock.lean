import PaintBlockPool
import DottieSphere

/-!
One spare transverse coordinate turns an inequality on an entire finite
sample into membership of a fixed Dottie sphere. The sphere is chosen
before the sample or the budget. Finding a compatible vector remains
a condition on the data.
-/
noncomputable section
namespace FieldTarget.Spire.Radial
open Block Finset
variable {ι : Type} [Fintype ι]

/-- The option none coordinate records the unspent squared radius. -/
def addCoordinate (D B : ℝ) (w x y : ι → ℝ) (b h : ℝ) : Option ι → ℝ
  | none => h
  | some i => √(D/B*w i) * err x y b i

theorem size_error (D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (b h : ℝ) :
    size (addCoordinate D B w x y b h) =
      h^2 + D/B * loss univ w x y b := by
  unfold size loss
  rw [Fintype.sum_option,Finset.mul_sum]
  refine congrArg (h^2 + ·) (Finset.sum_congr rfl ?_)
  intro i _
  simp only [addCoordinate,mul_pow,Real.sq_sqrt (mul_nonneg (div_pos hD hB).le (hw i)),mul_assoc]

theorem fit_on_sphere (D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : 0 < xx univ w x) :
    variance univ w x y ≤ B ↔
      ∃ b h : ℝ, size (addCoordinate D B w x y b h) = D := by
  have hd := div_pos hD hB
  have hid : D/B*B = D := div_mul_cancel₀ _ hB.ne'
  constructor
  · intro hv
    have hx : 0 ≤ D - D/B * variance univ w x y := by
      linarith only [mul_le_mul_of_nonneg_left hv hd.le,hid]
    refine ⟨best univ w x y,√(D - D/B * variance univ w x y),?_⟩
    rw [size_error _ _ hD hB _ _ _ hw,Real.sq_sqrt hx,loss_at_best w x y hp]
    ring
  · rintro ⟨b,h,he⟩
    rw [size_error _ _ hD hB _ _ _ hw] at he
    apply (min_loss w x y hp b).trans
    apply le_of_mul_le_mul_left _ hd
    linarith only [he,hid,sq_nonneg h]

def accepted (Y r : ℝ) (v : Option ι → ℝ) : Prop :=
  let z := diag (rise r) v
  size v = r^2 - rise r^2 ∧ rad size z = r ∧ T Y size z = z ∧ pair Y size (z,z) = (z,z)

theorem any_height_fit (Y M : ℝ) (hY : 0 < Y) :
    ∃ r : ℝ, M < r ∧ 0 < r^2 - rise r^2 ∧
      ∀ (w x y : ι → ℝ), (∀ i, 0 ≤ w i) → 0 < xx univ w x →
      ∀ B : ℝ, 0 < B →
      (variance univ w x y ≤ B ↔
        ∃ b h : ℝ, accepted Y r (addCoordinate (r^2 - rise r^2) B w x y b h)) := by
  obtain ⟨r,hr,hD,_,hR⟩ := any_height (ι := Option ι) Y M hY
  refine ⟨r,hr,hD,?_⟩
  intro w x y hw hp B hB
  rw [fit_on_sphere _ _ hD hB _ _ _ hw hp]
  constructor
  · rintro ⟨b,h,hs⟩
    exact ⟨b,h,hs,hR _ hs⟩
  · rintro ⟨b,h,ha⟩
    exact ⟨b,h,ha.1⟩

#print axioms size_error
#print axioms fit_on_sphere
#print axioms any_height_fit
end FieldTarget.Spire.Radial
