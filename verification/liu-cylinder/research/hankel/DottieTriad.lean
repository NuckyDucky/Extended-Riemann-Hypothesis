import MemeTriad
import DottieMarks

/-!
Three squared colors forget precisely antipodes. One sign bit, sampled
from the stronger component of the old Dottie mark, resolves that choice.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Triad
open FieldTarget.Spire

theorem antipodes (x y : ℝ) : paint (-x) (-y) = paint x y := by
  funext i
  fin_cases i <;> simp [paint] <;> ring

theorem same_colors {x y u v : ℝ} :
    paint x y = paint u v ↔ (x = u ∧ y = v) ∨ (x = -u ∧ y = -v) := by
  constructor
  · intro h
    have he : (⟨x,y⟩:ℂ)^2 = (⟨u,v⟩:ℂ)^2 := by rw [← square,← square,h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp|hn
    · exact Or.inl ⟨congrArg Complex.re hp,congrArg Complex.im hp⟩
    · exact Or.inr ⟨congrArg Complex.re hn,congrArg Complex.im hn⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact antipodes u v

def strong (x y : ℝ) : ℝ := if y^2 ≤ x^2 then x else y
def bit (x y : ℝ) : Prop := 0 ≤ strong x y

theorem strong_neg (x y : ℝ) : strong (-x) (-y) = -strong x y := by
  simp only [strong,neg_sq]
  split <;> rfl

theorem margin (x y : ℝ) : mass (paint x y) ≤ 2 * strong x y ^ 2 := by
  rw [total,strong]
  split <;> linarith

theorem readable_axis (x y : ℝ) :
    (2 * paint x y 0 ≥ mass (paint x y)) ↔ y^2 ≤ x^2 := by
  rw [total]
  change 2*x^2 ≥ _ ↔ _
  constructor <;> intro h <;> linarith only [h]

theorem one_bit {x y u v : ℝ} (hc : paint x y = paint u v) (hb : bit x y ↔ bit u v) :
    x = u ∧ y = v := by
  rcases same_colors.mp hc with ok | ⟨rfl,rfl⟩
  · exact ok
  · unfold bit at hb
    rw [strong_neg] at hb
    have hz : strong u v = 0 := by
      rcases le_total 0 (strong u v) with h|h
      · linarith only [h,hb.mpr h]
      · linarith only [h,hb.mp (neg_nonneg.mpr h)]
    have he := margin u v
    rw [total,hz] at he
    constructor <;> nlinarith only [he,sq_nonneg u,sq_nonneg v]

def dottieColors (z : H × H) := paint z.1.imJ z.2.imJ

def dottieBit (L : H) (z : H × H) : Prop :=
  let a := tagged L z
  if 2*dottieColors z 0 ≥ mass (dottieColors z) then
    0 ≤ a.2.snd.re
  else
    0 ≤ -a.1.snd.re

theorem reads_bit (L : H) (z : H × H) :
    dottieBit L z ↔ bit z.1.imJ z.2.imJ := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj (tag_signed L z)
  simp only [dottieBit,dottieColors,readable_axis,ha,hb,neg_neg,bit,strong]
  split <;> rfl

theorem dottie_one_bit (L M : H) (y a b c z u v w : ℝ)
    (hre : (point y a b c).1.re = (point z u v w).1.re)
    (hcol : dottieColors (point y a b c) = dottieColors (point z u v w))
    (hsign : dottieBit L (point y a b c) ↔ dottieBit M (point z u v w)) :
    point y a b c = point z u v w := by
  rw [reads_bit,reads_bit] at hsign
  unfold dottieColors at hcol
  obtain ⟨hj,hk⟩ := one_bit hcol hsign
  have he : signedFrame (point y a b c) = signedFrame (point z u v w) := by
    simp only [signedFrame,hre,hj,hk]
  exact (one_axis y a b c).symm.trans
    ((congrArg fromFrame he).trans (one_axis z u v w))

theorem fundamental_loss (y a b c : ℝ) :
    dottieColors (point y a (-b) (-c)) = dottieColors (point y a b c) ∧
    flat (point y a (-b) (-c)).1 = flat (point y a b c).1 ∧
    flat (point y a (-b) (-c)).2 = flat (point y a b c).2 := by
  refine ⟨?_,hidden_angle y a (-b) (-c) b c⟩
  simp [dottieColors,point,first,second,antipodes]

theorem signed_factor (L : H) (z : H × H) :
    mass (dottieColors z) ≤ 2 * strong (tagged L z).2.snd.re (-(tagged L z).1.snd.re)^2 := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj (tag_signed L z)
  rw [ha,hb,neg_neg]
  exact margin _ _

#print axioms dottie_one_bit
#print axioms fundamental_loss
#print axioms signed_factor
end FieldTarget.CylinderThesis.Triad
