import LiuOpeningVolume

/-! Liu pp. 13–15. Finite cutoffs only. The mixed term is the fresh
coefficient of the same quadratic form, with no sign imposed on it. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Opening
open Finset

def carry (r s t : ℝ) : ℤ := ⌊r + t⌋ - ⌊s + t⌋ - ⌊r - s⌋

/-- r = u/(ℓ A), s = u/(ℓ B), t = 1/ℓ. The upper endpoint is excluded. -/
theorem two_fibers {r s t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hs : 0 ≤ s) (hrs : s ≤ r) (hr : r < 1-t) :
    carry r s (1-t) = (if t ≤ r ∧ s < t then 1 else 0) ∧ carry r s t = 0 := by
  have low' (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ r) :
      ⌊x + t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  have high' (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ r) :
      ⌊x+(1-t)⌋ = if t ≤ x then 1 else 0 := by
    split
    · apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    · exact Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  have h : ⌊r-s⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith,by linarith⟩
  simp only [carry,h,low' r (by linarith) le_rfl,low' s hs hrs,
    high' r (by linarith) le_rfl,high' s hs hrs]
  by_cases u : t ≤ s
  · simp [u,le_trans u hrs,not_lt.mpr u]
  · simp [u,lt_of_not_ge u]

variable {ι ε : Type} (K : Form ι ε)

def form (u : ι → ℝ) : ℝ := ∑ e ∈ K.edges, K.coeff e * (u (K.left e) * u (K.right e))
def both (x y : ℝ) : DualNumber ℝ := ⟨x,y⟩
def jet (D S : ι → ℝ) : DualNumber ℝ :=
  ∑ e ∈ K.edges, both (K.coeff e) 0 *
    (both (D (K.left e)) (S (K.left e)) * both (D (K.right e)) (S (K.right e)))

theorem components (D S : ι → ℝ) :
    (jet K D S).fst = form K D ∧
    (jet K D S).snd = form K (D+S) - form K D - form K S := by
  unfold jet form
  constructor
  · rw [TrivSqZeroExt.fst_sum]
    rfl
  · rw [← sum_sub_distrib,← sum_sub_distrib]
    simp only [TrivSqZeroExt.snd_sum]
    apply sum_congr rfl
    intro e _
    simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mul,Pi.add_apply]
    simp [both]
    ring

theorem expand (D S : ι → ℝ) (a b : ℝ) :
    form K (a • D + b • S) =
      a^2 * (jet K D S).fst + a*b * (jet K D S).snd + b^2 * form K S := by
  rw [(components K D S).1,(components K D S).2]
  simp only [form,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp
  ring

/-- D's leaf charge and the discarded maximum, combined *before*
the estimate. Only one linear combination of the two readings enters. -/
theorem carry_price (D S : ι → ℝ) (a b Z : ℝ) :
    a*(Z-a)*form K D + form K (a • D + b • S) =
      a * (Z * (jet K D S).fst + b * (jet K D S).snd) + b^2 * form K S := by
  rw [expand,(components K D S).1]
  ring

theorem two_caps (D S : ι → ℝ) {a b Z η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : b ≤ Z)
    (h0 : form K D ≤ η) (h1 : form K (D+S) - form K S ≤ η) :
    a*(Z-a)*form K D + form K (a • D + b • S) ≤ a*Z*η + b^2*form K S := by
  rw [carry_price,(components K D S).1,(components K D S).2]
  have a0 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz)
  have a1 := mul_le_mul_of_nonneg_left h1 hb
  rw [mul_assoc a Z η]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [a0,a1]) ha) _

end PrimeHorn.InnerPaint.Opening
end
open PrimeHorn.InnerPaint.Opening
#print axioms two_fibers
#print axioms components
#print axioms expand
#print axioms carry_price
#print axioms two_caps
