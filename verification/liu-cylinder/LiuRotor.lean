import CylinderDualPlanimeter
import SignedPrimePairTwistPaint
import LiuParity
import Mathlib.GroupTheory.OrderOfElement

/-!
Keep an ordered product alongside a conjugation. The first component is the
original quaternion paint. Its square-zero component remembers which lift
of the rotation was used. The three axes have the project's original signs.
-/
noncomputable section
namespace FieldTarget.LiuRotor
open PrimeHorn PrimePairs
open scoped Quaternion DualNumber

abbrev H := Quaternion ℝ

/-- The requested 60 degree element and its 30 degree square root. -/
def sixth : H := ⟨1/2,0,0,Real.sqrt 3/2⟩
def twelfth : H := ⟨Real.sqrt 3/2,0,0,1/2⟩

theorem square : twelfth ^ 2 = sixth := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [pow_two]
  apply Quaternion.ext <;> simp [twelfth,sixth] <;> nlinarith only [h]

theorem cube : twelfth ^ 3 = TwistPaint.K := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [show (3:ℕ) = 2+1 by decide,pow_succ,square]
  apply Quaternion.ext <;> simp [sixth,twelfth,TwistPaint.K] <;> nlinarith only [h]

/-- Use the recorded corner rotor in the real quaternion frame. -/
def turn : H :=
  let v := CylinderTripletFrames.turnRotor
  ⟨v.re,v.imI,v.imJ,v.imK⟩

theorem turn_i : paint turn CubicProbe.root = twelfth := by
  apply Quaternion.ext <;>
    norm_num [paint,turn,CylinderTripletFrames.turnRotor_eq,CubicProbe.root,twelfth] <;> ring

theorem turn_square : paint turn (CubicProbe.root ^ 2) = sixth := by
  rw [CubicProbe.square_reverse_rotor]
  apply Quaternion.ext <;>
    norm_num [paint,turn,CylinderTripletFrames.turnRotor_eq,sixth] <;> ring

theorem turn_k : paint turn twelfth = star TwistPaint.rootJ := by
  apply Quaternion.ext <;>
    norm_num [paint,turn,CylinderTripletFrames.turnRotor_eq,twelfth,TwistPaint.rootJ] <;> ring

theorem order_twelve (q : H) (hs : q ^ 6 = -1) (hf : (q ^ 4).re = -1/2) :
    orderOf q = 12 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [show (12:ℕ) = 6*2 by decide,pow_mul,hs]
    norm_num
  · intro p hp hd
    have h : p = 2 ∨ p = 3 := by
      have he : p ∣ 2^2 * 3 := hd
      rcases hp.dvd_mul.mp he with h2|h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3)
    rcases h with rfl|rfl
    · change q ^ 6 ≠ 1
      rw [hs]
      intro e
      have := congrArg (fun v : H => v.re) e
      norm_num at this
    · change q ^ 4 ≠ 1
      intro e
      rw [e] at hf
      norm_num at hf

theorem k_six : twelfth ^ 6 = -1 := by
  rw [show (6:ℕ)=3*2 by decide,pow_mul,cube,pow_two]
  apply Quaternion.ext <;> norm_num [TwistPaint.K]

theorem k_order : orderOf twelfth = 12 := by
  apply order_twelve _ k_six
  rw [show (4:ℕ) = 3+1 by decide,pow_succ,cube]
  norm_num [twelfth,TwistPaint.K]

theorem j_order : orderOf TwistPaint.rootJ = 12 := by
  apply order_twelve
  · rw [show (6:ℕ)=3*2 by decide,pow_mul,TwistPaint.rootJ_cube,pow_two]
    apply Quaternion.ext <;> norm_num [TwistPaint.J]
  · rw [show (4:ℕ) = 3+1 by decide,pow_succ,TwistPaint.rootJ_cube]
    norm_num [TwistPaint.rootJ,TwistPaint.J]

theorem i_order : orderOf CubicProbe.root = 12 := by
  apply order_twelve _ CubicProbe.sixth_neg_one
  rw [show (4:ℕ) = 3+1 by decide,pow_succ,CubicProbe.cube_minusI]
  norm_num [CubicProbe.root,CubicProbe.minusI]

theorem orders : orderOf sixth = 6 ∧ orderOf (sixth ^ 2) = 3 := by
  have h : orderOf sixth = 6 := by
    rw [← square,orderOf_pow' _ (by decide),k_order]
    decide
  exact ⟨h,by rw [orderOf_pow' _ (by decide),h]; decide⟩

def pack (a b : H) : DualNumber H := ⟨a,b⟩

/-- Perturb only the last factor. The second component reads the ordered path. -/
def mark (r q : H) : DualNumber H :=
  pack (r*q) 0 * pack (star r) 1

theorem components (r q : H) : (mark r q).fst = paint r q ∧ (mark r q).snd = r*q := by
  refine ⟨rfl,?_⟩
  rw [mark,DualNumber.snd_mul]
  change (r*q)*1 + (0:H)*star r = r*q
  simp

/-- Measuring a marked square recovers twice the original quaternion. -/
theorem marked_square (q : H) : (pack q 1 ^ 2).fst = q^2 ∧ (pack q 1 ^ 2).snd = q+q := by
  rw [pow_two,pow_two]
  refine ⟨rfl,?_⟩
  rw [DualNumber.snd_mul]
  change q*1 + 1*q = q+q
  simp

theorem opposite (r q : H) :
    (mark (-r) q).fst = (mark r q).fst ∧ (mark (-r) q).snd = -(mark r q).snd := by
  rw [(components _ _).1,(components _ _).1,(components _ _).2,(components _ _).2]
  simp [paint]

/-- Six further steps leave the old paint unchanged and flip the saved order. -/
theorem half_turn (a : ℕ) (q : H) :
    (mark (twelfth^(a+6)) q).fst = (mark (twelfth^a) q).fst ∧
    (mark (twelfth^(a+6)) q).snd = -(mark (twelfth^a) q).snd := by
  rw [pow_add,k_six,mul_neg_one]
  exact opposite _ _

theorem injective {q : H} (hq : q ≠ 0) : Function.Injective (fun r => mark r q) := by
  intro a b he
  have h := congrArg TrivSqZeroExt.snd he
  change (mark a q).snd = (mark b q).snd at h
  rw [(components _ _).2,(components _ _).2] at h
  exact mul_right_cancel₀ hq h

/-- All twelve powers remain distinguishable from a known nonzero input. -/
theorem twelve_readings {q : H} (hq : q ≠ 0) (a b : ℕ) :
    mark (twelfth^a) q = mark (twelfth^b) q ↔ a % 12 = b % 12 := by
  have h : IsOfFinOrder twelfth := orderOf_pos_iff.mp (by rw [k_order]; decide)
  rw [show mark (twelfth^a) q = mark (twelfth^b) q ↔ twelfth^a = twelfth^b from
    (injective hq).eq_iff, h.pow_inj_mod,k_order]

/-- This statement covers a different rotor at every prime. -/
theorem prime_tag (r q : ℕ → H) (p : ℕ) (hp : p.Prime) :
    let x := fun n => mark (r n) (q n)
    (Real.log p)⁻¹ • (LiuParity.track (LiuParity.ink x) p -
      LiuParity.track (LiuParity.ink x) (p-1)) = mark (r p) (q p) := by
  dsimp only
  rw [LiuParity.unpaint _ p hp]
  exact inv_smul_smul₀ (Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))).ne' _

end FieldTarget.LiuRotor
end

#print axioms FieldTarget.LiuRotor.turn_i
#print axioms FieldTarget.LiuRotor.turn_square
#print axioms FieldTarget.LiuRotor.turn_k
#print axioms FieldTarget.LiuRotor.marked_square
#print axioms FieldTarget.LiuRotor.half_turn
#print axioms FieldTarget.LiuRotor.i_order
#print axioms FieldTarget.LiuRotor.j_order
#print axioms FieldTarget.LiuRotor.orders
#print axioms FieldTarget.LiuRotor.twelve_readings
#print axioms FieldTarget.LiuRotor.prime_tag
