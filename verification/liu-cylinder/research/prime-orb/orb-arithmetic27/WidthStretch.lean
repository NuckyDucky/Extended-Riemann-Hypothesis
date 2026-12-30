import WidthTiles

/-! ## Moving one interval by a power of the digit prime -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

def stretch (a : ℕ) : ℝ := (F.q:ℝ)^a / (F.b*F.D:ℝ)

lemma sp (a : ℕ) : 0 < F.stretch a :=
  div_pos (pow_pos (zero_lt_one.trans F.qreal) _) (mul_pos F.br F.dr)

lemma stretch_le (a : ℕ) : 1/((F.b:ℝ)*F.D) ≤ F.stretch a :=
  div_le_div_of_nonneg_right (one_le_pow₀ F.qreal.le) (mul_pos F.br F.dr).le

def cell (i a : ℕ) : ℝ × ℝ :=
  (F.stretch a * F.cut i, F.stretch a * F.cut (i+1))

lemma room (i a : ℕ) :
    1/(2*(F.b:ℝ)*F.D) ≤ (F.cell i a).2 - (F.cell i a).1 := by
  change _ ≤ F.stretch a * F.cut (i+1) - F.stretch a * F.cut i
  rw [← mul_sub,show 1/(2*(F.b:ℝ)*F.D) = 1/((F.b:ℝ)*F.D)*(1/2) by ring]
  exact mul_le_mul (F.stretch_le a) (F.cut_step i) (by norm_num) (F.sp a).le

lemma edges {i : ℕ} (hi : i ∈ F.indices) (a : ℕ) :
    (F.q:ℝ)^a/F.b ≤ (F.cell i a).1 ∧
      (F.cell i a).2 ≤ (F.q:ℝ)^(a+1)/F.b := by
  have b := F.br
  have d := F.dr
  have u := mul_le_mul_of_nonneg_left (F.cell_bounds hi).1 (F.sp a).le
  have v := mul_le_mul_of_nonneg_left (F.cell_bounds hi).2 (F.sp a).le
  refine ⟨le_trans (le_of_eq ?_) u,v.trans_eq ?_⟩
  · rw [stretch]; field_simp
  · rw [stretch,pow_succ]; field_simp

lemma limits {i a : ℕ} (hi : i ∈ F.indices) (ha : a ≤ F.r) :
    1 / (F.b:ℝ) ≤ (F.cell i a).1 ∧ (F.cell i a).2 ≤ F.b := by
  obtain ⟨u,v⟩ := F.edges hi a
  refine ⟨(div_le_div_of_nonneg_right (one_le_pow₀ F.qreal.le) F.br.le).trans u,v.trans ?_⟩
  rw [div_le_iff₀ F.br,← sq,← F.power]
  exact pow_le_pow_right₀ F.qreal.le (Nat.succ_le_succ ha)

lemma separate {i j a c : ℕ} (hi : i ∈ F.indices) (hj : j ∈ F.indices)
    (ne : i ≠ j ∨ a ≠ c) :
    (F.cell i a).2 ≤ (F.cell j c).1 ∨ (F.cell j c).2 ≤ (F.cell i a).1 := by
  have diff (x y b d : ℕ) (hx : x ∈ F.indices) (hy : y ∈ F.indices) (h : b < d) :
      (F.cell x b).2 ≤ (F.cell y d).1 :=
    (F.edges hx b).2.trans ((div_le_div_of_nonneg_right
      (pow_le_pow_right₀ F.qreal.le h) F.br.le).trans (F.edges hy d).1)
  rcases lt_trichotomy a c with h|rfl|h
  · exact Or.inl (diff _ _ _ _ hi hj h)
  · rcases (ne.resolve_right (not_not.mpr rfl)).lt_or_gt with h|h
    · exact Or.inl (mul_le_mul_of_nonneg_left (F.cut_mono.monotone h) (F.sp a).le)
    · exact Or.inr (mul_le_mul_of_nonneg_left (F.cut_mono.monotone h) (F.sp a).le)
  · exact Or.inr (diff _ _ _ _ hj hi h)

end Frame

#print axioms Frame.room
#print axioms Frame.limits
#print axioms Frame.separate
end OrbArithmetic.Sampling
