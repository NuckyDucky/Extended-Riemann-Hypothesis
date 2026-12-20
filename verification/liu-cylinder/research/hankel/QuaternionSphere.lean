import QuaternionFit

/-!
The fitted direction is orthogonal to the residual. Thus we can spend
the balance by changing the slope to either boundary value. The input
row itself indexes the sphere. The radius is independent of the row.
-/
noncomputable section
namespace FieldTarget.Spire.Radial
open Finset Block
open FieldTarget.CylinderThesis.Triad (s)
variable {ι : Type} (S : Finset ι) (w x y : ι → ℝ)

/-- The two choices use only the second coefficient, the mass and the budget. -/
def residual (D B b : ℝ) : S → ℝ := fun i =>
  √(D/B*w i) * err x y b i

theorem residual_size (hw : ∀ i ∈ S, 0 ≤ w i) {D B : ℝ} (hD : 0 < D)
    (hB : 0 < B) (b : ℝ) :
    size (residual S w x y D B b) = D / B * loss S w x y b := by
  unfold size residual loss
  rw [Finset.mul_sum, ← Finset.sum_attach S (fun i => D / B * (w i * err x y b i ^ 2))]
  change (∑ i ∈ S.attach, _) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (div_pos hD hB).le (hw i i.property)),mul_assoc]

def hit (Y r B b : ℝ) : Prop :=
  let v := residual S w x y (r^2 - rise r^2) B b
  let z := diag (rise r) v
  size v = r^2 - rise r^2 ∧ rad size z = r ∧ T Y size z = z ∧ pair Y size (z,z) = (z,z)

/-- The radius is chosen before the index type, the data or the budget. -/
theorem quaternion_sphere (Y M : ℝ) (hY : 0 < Y) :
    ∃ r : ℝ, M < r ∧ 0 < r^2 - rise r^2 ∧
      ∀ {α : Type} (U : Finset α) (u a f : α → ℝ), (∀ i ∈ U, 0 ≤ u i) →
      0 < xx U u a → ∀ B : ℝ, 0 < B →
      let z := scan U u a f
      let L := xx U u a
      ((∃ b : ℝ, loss U u a f b ≤ B) ↔ 0 ≤ surplus L B z) ∧
      ∀ σ : ℝ, σ^2 = 1 →
        (0 ≤ surplus L B z ↔ hit U u a f Y r B (boundary L B z σ)) := by
  obtain ⟨r,hm,hr,hs,hYr,hd⟩ := high_level Y M hY
  refine ⟨r,hm,hd,?_⟩
  intro α U u a f hu hp B hb z L
  refine ⟨can_fit U u a f hu hp B,?_⟩
  intro σ hσ
  let b := boundary L B z σ
  let v := residual U u a f (r^2-rise r^2) B b
  have hsize : size v = (r^2-rise r^2) / B * loss U u a f b :=
    residual_size _ _ _ _ hu hd hb b
  constructor
  · intro h
    have hf : loss U u a f b = B := boundary_loss U u a f hu hp B σ hσ h
    rw [hf,div_mul_cancel₀ _ hb.ne'] at hsize
    have ht := diagonal hr hs.ne' size v hsize
    rw [hYr] at ht
    refine ⟨hsize,?_,ht,Prod.ext ht ht⟩
    change √(rise r ^ 2 + size v) = r
    rw [hsize,show rise r ^ 2 + (r^2-rise r^2) = r^2 by ring, Real.sqrt_sq hr.le]
  · intro h
    apply (can_fit U u a f hu hp B).mp
    refine ⟨b,?_⟩
    apply le_of_mul_le_mul_left _ (div_pos hd hb)
    rw [div_mul_cancel₀ _ hb.ne',← hsize]
    exact h.1.le

#print axioms residual_size
#print axioms quaternion_sphere
end FieldTarget.Spire.Radial
