import LiuRingPaint

/-! A signed reading for any two distinct points on the same fixed circle.
The loss in squared length retains exactly the product of the two masses.
A signed projection still distinguishes their order, even for antipodes. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Finset Spire LiuDifference LiuPrime
open scoped Classical

abbrev Vec := ℝ × ℝ
def square (v : Vec) := v.1^2 + v.2^2
def dot (u v : Vec) := u.1*v.1 + u.2*v.2
def state (x : ℝ) (v : Vec) := (first x v.1 v.2,second x v.1 v.2)

theorem on_circle {r : ℝ} (hr : r ∈ Set.Ioo (π/4) (π/2)) (v : Vec)
    (hv : square v = (r^2-rise r^2)/(level r)^2) :
    let z := state ((level r)⁻¹ * rise r) v
    step (param (level r)) z = z := by
  have hp : 0 < r := by linarith [hr.1,pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,pi_pos])
  have hy : 0 < level r := by unfold level; positivity
  have he : (level r*v.1)^2 + (level r*v.2)^2 = r^2-rise r^2 := by
    rw [mul_pow,mul_pow,← mul_add,← square,hv,mul_div_cancel₀ _ (by positivity)]
  have ha : point (level r) (rise r) (level r*v.1) (level r*v.2) =
      state ((level r)⁻¹ * rise r) v := by
    apply Prod.ext <;> apply Quaternion.ext <;> simp [state,point,first,second,hy.ne']
  rw [← ha]
  exact fixed hr _ _ he

def signed (L : H) (x : ℝ) (v : Vec) : Vec :=
  let w := tagged L (state x v)
  (w.2.snd.re, -w.1.snd.re)

theorem signed_eq (L : H) (x : ℝ) (v : Vec) : signed L x v = v := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj (tag_signed L (state x v))
  simp only [signed,hp,hq,neg_neg]
  rfl

theorem chord_pos {u v : Vec} (hne : u ≠ v) : 0 < square (u-v) := by
  simp only [square,Prod.fst_sub,Prod.snd_sub]
  by_contra! h
  apply hne
  exact Prod.ext (by nlinarith [sq_nonneg (u.2-v.2)]) (by nlinarith [sq_nonneg (u.1-v.1)])

variable (K : Type) [Field K]

def taggedSum (L : H) (x : ℝ) (u v : Vec) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :=
  ∑ p ∈ P, a p • signed L x (if Split K p then v else u)

theorem resolve (L : H) (x : ℝ) (u v : Vec) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    taggedSum K L x u v P a = nonsplit K P a • u + splitMass K P a • v := by
  rw [taggedSum,nonsplit,splitMass,Finset.sum_smul,Finset.sum_smul,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [signed_eq]; split <;> simp

theorem lost_square (L : H) (x : ℝ) (u v : Vec) (hs : square u = square v)
    (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    (total P a)^2 * square u - square (taggedSum K L x u v P a) =
      square (u-v) * nonsplit K P a * splitMass K P a := by
  rw [resolve,← partition K P a]
  simp only [square,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination ((splitMass K P a)^2 + nonsplit K P a * splitMass K P a) * hs

/-- Project the marked sum toward the nonsplit label, with its sign. -/
theorem signed_difference (L : H) (x : ℝ) {u v : Vec} (hs : square u = square v)
    (hne : u ≠ v) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    2 * dot (u-v) (taggedSum K L x u v P a) / square (u-v) =
       nonsplit K P a - splitMass K P a := by
  rw [div_eq_iff (chord_pos hne).ne',resolve]
  simp only [dot,square,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination (nonsplit K P a + splitMass K P a) * hs

theorem recover_split (L : H) (x : ℝ) {u v : Vec} (hs : square u = square v)
    (hne : u ≠ v) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    total P a / 2 - dot (u-v) (taggedSum K L x u v P a) / square (u-v) =
      splitMass K P a := by
  have hi := signed_difference K L x hs hne P a
  rw [mul_div_assoc] at hi
  linarith [partition K P a]


/-- Tune the split label so one signed coordinate directly implements
the multiplier. The two labels have a common radius. -/
def splitLabel (R : ℝ) : Vec :=
  (R*(1-theta),R*√(1-(1-theta)^2))

theorem equal_radius (R : ℝ) : square (splitLabel R) = square (R,0) := by
  have h : 0 ≤ 1-(1-theta)^2 := by nlinarith [theta_range.1,theta_range.2]
  simp only [square,splitLabel,mul_pow,Real.sq_sqrt h]
  ring

variable [NumberField K]

theorem single_read (L : H) (x : ℝ) {R : ℝ} (hr : R ≠ 0)
    (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    (taggedSum K L x (R,0) (splitLabel R) P a).1 / R -
      (1-theta/Module.finrank ℚ K) = discrepancy K P a := by
  rw [resolve,discrepancy,← partition K P a]
  simp only [Prod.fst_add,Prod.smul_fst,splitLabel,smul_eq_mul]
  field_simp
  ring

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.on_circle
#print axioms FieldTarget.RingPaint.lost_square
#print axioms FieldTarget.RingPaint.recover_split
#print axioms FieldTarget.RingPaint.equal_radius
#print axioms FieldTarget.RingPaint.single_read
