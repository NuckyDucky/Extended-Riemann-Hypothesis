import DottieBlock

/-!
Read the slope directly from the k component of the ordered quaternion
integral. The residual has zero k component. A known quadratic gives
the two possible slopes on the boundary, without a spare coordinate.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Second Finset
open FieldTarget.CylinderThesis.Triad (s)
variable {ι : Type} (S : Finset ι) (w x y : ι → ℝ)

/-- The stored mixed component is twice the coefficient of w². -/
def secondInk (u : R) : H :=
  ⟨u.snd.snd.re/2,u.snd.snd.imI/2,u.snd.snd.imJ/2,u.snd.snd.imK/2⟩

theorem recover_ink (z : H) : secondInk (jet 1 0 z) = z := by
  have h : (jet 1 0 z).snd.snd = z + z := rfl
  unfold secondInk
  rw [h]
  apply Quaternion.ext <;> simp

def scan : H :=
  secondInk (integrate (fun i => √(w i) * x i) (fun i => √(w i) * y i) S.toList)

def slope (D : ℝ) (z : H) := (z.imK / s) / D
def remainder (D : ℝ) (z : H) := z.re - D - (z.imK / s)^2 / D
def surplus (D B : ℝ) (z : H) := (z.imK / s)^2 - D * (z.re - D - B)

theorem scan_parts (hw : ∀ i ∈ S, 0 ≤ w i) :
    (scan S w x y).re = xx S w x + xx S w y ∧
    (scan S w x y).imK / s = xy S w x y := by
  rw [scan, weighted S w x y hw, recover_ink, (read _ _ _).1, (read _ _ _).2.2]
  simp only [xx,xy,mul_add,Finset.sum_add_distrib,and_self]

theorem from_ink (hw : ∀ i ∈ S, 0 ≤ w i) :
    slope (xx S w x) (scan S w x y) = best S w x y ∧
    remainder (xx S w x) (scan S w x y) = variance S w x y := by
  obtain ⟨hr,hk⟩ := scan_parts S w x y hw
  simp [slope,remainder,hr,hk,variance,best]

theorem balance (hw : ∀ i ∈ S, 0 ≤ w i) (b : ℝ) :
    (scan S w x (err x y b)).imK / s = xy S w x y - b*xx S w x := by
  rw [(scan_parts _ _ _ _ hw).2]
  unfold xy xx err
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem close_k (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) :
    (scan S w x (err x y (slope (xx S w x) (scan S w x y)))).imK = 0 := by
  have h := balance S w x y hw (best S w x y)
  rw [best,div_mul_cancel₀ _ hp.ne',sub_self] at h
  rw [(from_ink _ _ _ _ hw).1]
  exact (div_eq_zero_iff.mp h).resolve_right
    FieldTarget.CylinderThesis.Triad.s_pos.ne'

theorem surplus_eq (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) (B : ℝ) :
    surplus (xx S w x) B (scan S w x y) =
      xx S w x * (B - variance S w x y) := by
  obtain ⟨hr,hk⟩ := scan_parts S w x y hw
  rw [surplus,hr,hk,variance]
  field_simp
  ring

theorem can_fit (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) (B : ℝ) :
    (∃ b : ℝ, loss S w x y b ≤ B) ↔ 0 ≤ surplus (xx S w x) B (scan S w x y) := by
  rw [surplus_eq S w x y hw hp, mul_nonneg_iff_of_pos_left hp, sub_nonneg]
  constructor
  · rintro ⟨b,hb⟩
    exact (min_loss w x y hp b).trans hb
  · intro hv
    exact ⟨_, (loss_at_best _ _ _ hp).le.trans hv⟩

def boundary (D B : ℝ) (z : H) (sign : ℝ) :=
  slope D z + sign * √(surplus D B z) / D

theorem boundary_loss (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) (B σ : ℝ)
    (hs : σ^2 = 1) (ht : 0 ≤ surplus (xx S w x) B (scan S w x y)) :
    loss S w x y (boundary (xx S w x) B (scan S w x y) σ) = B := by
  rw [completing_square _ _ _ _ hp, boundary, (from_ink S w x y hw).1,
    add_sub_cancel_left, div_pow, mul_pow,hs,one_mul,Real.sq_sqrt ht, surplus_eq _ _ _ _ hw hp]
  field_simp
  ring

theorem boundary_k (hw : ∀ i ∈ S, 0 ≤ w i) (hp : 0 < xx S w x) (B σ : ℝ) :
    let z := scan S w x y
    let D := xx S w x
    (scan S w x (err x y (boundary D B z σ))).imK / s = -σ*√(surplus D B z) := by
  dsimp only
  rw [balance S w x y hw, boundary,(from_ink _ _ _ _ hw).1,best,
    add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
  ring

#print axioms scan_parts
#print axioms from_ink
#print axioms close_k
#print axioms can_fit
#print axioms boundary_loss
#print axioms boundary_k
end FieldTarget.Spire.Block
