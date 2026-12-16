import LiuDifference
import OrientedLift

/-! A common integer precision for the two axes. Complete splitting selects
x-y. Its complement selects x+y. Both use the same prime powers. -/
noncomputable section
namespace FieldTarget.LiuAxes
open PrimePairs.CylinderDet LiuPrime Real Finset
open scoped Classical

def part (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (b : Bool) :=
  S.filter (fun p => tag p = b)

def height (x y : ℤ) : ℝ :=
  (1 - theta) * log |((x-y : ℤ) : ℝ)| + log |((x+y : ℤ) : ℝ)|

def cost (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ) : ℝ :=
  (1-theta) * bill (part S tag true) a + bill (part S tag false) a

theorem side_eq (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ)
    (b : Bool) : side S tag a b = (table (part S tag b) a).det := by
  rw [det_product]
  rfl

theorem coeff : 0 ≤ 1 - theta := by linarith [LiuDifference.theta_range.2]

theorem least {S : Finset Nat.Primes} {tag : Nat.Primes → Bool} {a : Nat.Primes → ℕ}
    {x y : ℤ} (hl : Lift S tag a x y) (hn : x^2 - y^2 ≠ 0) :
    cost S tag a ≤ height x y := by
  have h := (lift_iff S tag a x y).mp hl
  have ht : x-y ≠ 0 := fun he => hn (by rw [sub_eq_zero.mp he,sub_self])
  have hf : x+y ≠ 0 := fun he => hn (by rw [eq_neg_of_add_eq_zero_left he]; ring)
  have sideBound (b : Bool) (hb : signedForm x y b ≠ 0) :
      bill (part S tag b) a ≤ log |((signedForm x y b : ℤ) : ℝ)| := by
    apply Real.log_le_log
    · exact_mod_cast det_pos _ _
    · have hd := h b
      rw [side_eq] at hd
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hb) ((dvd_abs _ _).mpr hd)
  exact add_le_add (mul_le_mul_of_nonneg_left (sideBound true ht) coeff) (sideBound false hf)

theorem exact_height (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ)
    (h2 : ∀ p ∈ S, 2 < p.val) (z : ℝ) :
    cost S tag a ≤ z ↔ ∃ x y : ℤ, Lift S tag a x y ∧ x^2 - y^2 ≠ 0 ∧ height x y ≤ z := by
  constructor
  · intro hb
    obtain ⟨hl,hd,_⟩ := attaining S tag a h2
    refine ⟨_,_,hl,by rw [hd]; exact (det_pos _ _).ne',?_⟩
    obtain ⟨ht,hf⟩ := halves (side_odd S tag a h2 true) (side_odd S tag a h2 false)
    have pos (b : Bool) : 0 < (side S tag a b : ℝ) := by
      rw [side_eq]
      exact_mod_cast det_pos _ _
    change (1-theta) * log |(((side S tag a true + side S tag a false)/2 -
      (side S tag a false - side S tag a true)/2 : ℤ) : ℝ)| +
      log |(((side S tag a true + side S tag a false)/2 +
      (side S tag a false - side S tag a true)/2 : ℤ) : ℝ)| ≤ z
    rw [ht,hf,abs_of_pos (pos true),abs_of_pos (pos false),side_eq,side_eq]
    exact hb
  · rintro ⟨x,y,hl,hn,hh⟩
    exact (least hl hn).trans hh

variable (K : Type) [Field K] [NumberField K]

def tag (p : Nat.Primes) : Bool := decide (Split K p)

def main : ℝ := 1 - theta / Module.finrank ℚ K

def mass (S : Finset Nat.Primes) (x : Nat.Primes → ℝ) :=
  (1-theta) * total (part S (tag K) true) x + total (part S (tag K) false) x

theorem mass_eq (S : Finset Nat.Primes) (x : Nat.Primes → ℝ) :
    mass K S x = LiuDifference.discrepancy K S (fun p => x p * log p.val) + main K := by
  have hm : mass K S x = LiuDifference.total S (fun p => x p * log p.val) -
      theta * LiuDifference.splitMass K S (fun p => x p * log p.val) := by
    rw [mass,total,total,part,part,sum_filter,sum_filter,LiuDifference.total,
      LiuDifference.splitMass,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : Split K p <;> simp [tag,h]
    ring
  rw [hm,LiuDifference.discrepancy,main]
  ring

def loss (S : Finset Nat.Primes) :=
  (1-theta) * errorMass (part S (tag K) true) + errorMass (part S (tag K) false)

omit [NumberField K] in
theorem approx (S : Finset Nat.Primes) (x : Nat.Primes → ℝ) (hx : ∀ p, 0 ≤ x p) (n : ℕ) :
    cost S (tag K) (low x n) ≤ n * mass K S x ∧
    n * mass K S x ≤ cost S (tag K) (low x n) + loss K S := by
  obtain ⟨a,b,c⟩ := sandwich (part S (tag K) true) x (fun p _ => hx p) n
  obtain ⟨d,e,f⟩ := sandwich (part S (tag K) false) x (fun p _ => hx p) n
  unfold cost mass loss
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a coeff,d]
  · linarith only [mul_le_mul_of_nonneg_left b coeff,mul_le_mul_of_nonneg_left c coeff,e,f]

/-- One precision for the whole window. Its weighted rounding loss is at most E. -/
def precision (S : Finset Nat.Primes) (E : ℝ) : ℕ := ⌈loss K S / E⌉₊ + 1

omit [NumberField K] in
theorem precision_loss (S : Finset Nat.Primes) {E : ℝ} (hE : 0 < E) :
    loss K S ≤ precision K S E * E := by
  apply (div_le_iff₀ hE).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

def Fits (S : Finset Nat.Primes) (w : Nat.Primes → ℝ) (C E : ℝ) : Prop :=
  let n := precision K S E
  ∃ x y : ℤ, Lift S (tag K) (low w n) x y ∧ x^2 - y^2 ≠ 0 ∧
      height x y ≤ n * (main K + C * E)

/-- A cap on the original prime sum supplies an integer matrix at this precision. -/
theorem fits_of_le (S : Finset Nat.Primes) (h2 : ∀ p ∈ S, 2 < p.val)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) {C E : ℝ}
    (hb : LiuDifference.discrepancy K S (fun p => w p * log p.val) ≤ C * E) :
    Fits K S w C E := by
  unfold Fits
  dsimp only
  rw [← exact_height S _ _ h2]
  apply (approx K S w hw _).1.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mass_eq]
  linarith

/-- Conversely the cost of one unit in C covers rounding, for all shifts. -/
theorem le_of_fits (S : Finset Nat.Primes) (h2 : ∀ p ∈ S, 2 < p.val)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) {C E : ℝ} (hE : 0 < E)
    (hb : Fits K S w C E) :
    LiuDifference.discrepancy K S (fun p => w p * log p.val) ≤ (C+1) * E := by
  let n := precision K S E
  have hn : 0 < (n : ℝ) := by unfold n precision; positivity
  have hc := (exact_height S (tag K) (low w n) h2 (n * (main K + C*E))).mpr hb
  have ht := (approx K S w hw n).2.trans (add_le_add hc (precision_loss K S hE))
  rw [mass_eq] at ht
  apply (mul_le_mul_iff_right₀ hn).mp
  change (n:ℝ) * _ ≤ n * _ + n * E at ht
  linarith only [ht]

end FieldTarget.LiuAxes
#print axioms FieldTarget.LiuAxes.fits_of_le
#print axioms FieldTarget.LiuAxes.le_of_fits
#print axioms FieldTarget.LiuAxes.exact_height
#print axioms FieldTarget.LiuAxes.mass_eq
#print axioms FieldTarget.LiuAxes.approx
