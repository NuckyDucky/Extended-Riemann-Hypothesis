import CylinderRankPulse
import SquareCarryGaussian

/-! Use the actual cylinder weights in the two-cap calculation.
The ordinary and the nonsplit readings share a reference and scale.
A positive-area bound controls their difference. -/
noncomputable section
namespace FieldTarget.RankPaint
open PrimeHorn.InnerPaint.Opening NewtonReview.SquareTest.Carry
open LiuDifference NumberField
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def raw (S : Finset ℕ) (U V : ℝ) : ℝ :=
  (Module.finrank ℚ L : ℝ) * (total (primes V) (kernel S U V) - reference S U V)

def other (S : Finset ℕ) (U V : ℝ) : ℝ :=
  (Module.finrank ℚ L : ℝ) * nonsplit L (primes V) (kernel S U V) -
    ((Module.finrank ℚ L : ℝ) - 1) * reference S U V

def signal (S : Finset ℕ) (U V : ℝ) : ℝ :=
  (reference S U V - (Module.finrank ℚ L : ℝ) *
    splitMass L (primes V) (kernel S U V)) / 2

theorem two_readings (S : Finset ℕ) (U V : ℝ) :
    raw L S U V + 2 * signal L S U V = other L S U V := by
  rw [raw,other,signal,← partition L]
  ring

def cellForm (S : Finset ℕ) (U V C : ℝ) :=
  pencil (raw L S U V) (signal L S U V) C

theorem two_inputs (S : Finset ℕ) (U V C : ℝ) :
    let H := cellForm L S U V C
    form H base = raw L S U V ∧
    form H (base + mark 1) - form H (mark 1) = other L S U V := by
  simp only [cellForm,base_eq,increment,mul_one,two_readings,and_self]

/-- The signed information is recovered from the same mark as the
adjacent-moment calculation, applied here to the aggregate prime weights. -/
theorem fresh_reading {S : Finset ℕ} {U V : ℝ} (hs : S ⊆ cells U V) (C : ℝ) :
    (jet (cellForm L S U V C) base (mark 1)).snd =
      ∑ m ∈ S, DyadicPrimeWindow.cellWidth U V m * centeredSplitPrimeCellScore L m := by
  rw [cellForm,(painted _ _ _ _).2,signal]
  simp only [score,mul_sub,Finset.sum_sub_distrib]
  rw [subset_split L hs]
  unfold reference
  ring

theorem window_iff_other (U V E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔
      ∀ S ⊆ cells U V, other L S U V ≤ raw L S U V + E := by
  rw [window_iff_split]
  refine forall_congr' fun S => forall_congr' fun _ => ?_
  rw [← two_readings,signal]
  constructor <;> intro h <;> linarith only [h]

def priceBound (S : Finset ℕ) (U V C E : ℝ) : Prop :=
  let H := cellForm L S U V C
  ∀ a b Z : ℝ, 0 ≤ a → 0 ≤ b → b ≤ Z →
    a*(Z-a)*form H base + form H (a • base + b • mark 1) ≤
      a*Z*(raw L S U V + E) + b^2*form H (mark 1)

theorem price_iff (S : Finset ℕ) (U V C : ℝ) {E : ℝ} (he : 0 ≤ E) :
    priceBound L S U V C E ↔ other L S U V ≤ raw L S U V + E := by
  obtain ⟨h₀,h₁⟩ := two_inputs L S U V C
  constructor
  · intro h
    have hh := h 1 1 1 zero_le_one zero_le_one le_rfl
    simp only [one_smul,sub_self,mul_zero,zero_mul,zero_add,one_mul,one_pow] at hh
    linarith only [hh,h₁]
  · intro h a b Z ha hb hz
    exact two_caps _ _ _ ha hb hz (h₀.trans_le (le_add_of_nonneg_right he)) (h₁.trans_le h)

theorem window_iff_price (U V C : ℝ) {E : ℝ} (he : 0 ≤ E) :
    fieldGreenRankArea L U V ≤ E ↔
      ∀ S ⊆ cells U V, priceBound L S U V C E := by
  simp only [price_iff L _ _ _ _ he,window_iff_other]

theorem cofinal_iff_relative : Cofinal L ↔
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
      ∀ S ⊆ cells U ((1+δ)*U),
        other L S U ((1+δ)*U) ≤ raw L S U ((1+δ)*U) + Real.exp (κ*U) := by
  simp only [Cofinal,window_iff_other]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms fresh_reading
#print axioms window_iff_price
#print axioms cofinal_iff_relative
