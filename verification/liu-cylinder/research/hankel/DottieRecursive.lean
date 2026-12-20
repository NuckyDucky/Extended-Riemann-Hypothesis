import DottieTriad

/-!
A moving infinitesimal rotation of both the parameter and the input.
The mark survives each genuine dual-quaternion exponential, even when the
ordinary trajectory moves. No assumption about invertibility of exp is used.
-/
noncomputable section
namespace FieldTarget.Spire.Recursive
open NormedSpace Wind
open FieldTarget.CylinderThesis.Triad (dottieColors dottieBit dottie_one_bit bit reads_bit)

def tag (t x : H) : D := box x (bracket t x)

theorem tag_mul (t x y : H) : tag t (x*y) = tag t x * tag t y := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change bracket t (x*y) = x * bracket t y + bracket t x * y
    unfold bracket
    noncomm_ring

theorem tag_neg (t x : H) : tag t (-x) = -tag t x := by
  apply TrivSqZeroExt.ext
  · rfl
  · change bracket t (-x) = -bracket t x
    unfold bracket
    noncomm_ring

theorem tag_exp (t x : H) : exp (tag t x) = tag t (exp x) := by
  let +nondep : NormedAlgebra ℚ D := .restrictScalars ℚ ℝ D
  have hs : SemiconjBy (box 1 t) (box x 0) (tag t x) := by
    apply TrivSqZeroExt.ext
    · change 1*x = x*1
      simp
    · rw [DualNumber.snd_mul,DualNumber.snd_mul]
      change 1*0+t*x = x*t+bracket t x*1
      simp [bracket]
  have e := hs.exp_right.eq
  rw [dual_exp x 0 (by simp),mul_zero] at e
  have q := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul,DualNumber.snd_mul,project] at q
  change 1*0+t*exp x = exp x*t+(exp (tag t x)).snd*1 at q
  rw [mul_zero,zero_add,mul_one] at q
  apply TrivSqZeroExt.ext
  · exact project _
  · change _ = t*exp x-exp x*t
    rw [q,add_sub_cancel_left]

def seed (t : H) (z : H × H) : State := (tag t z.1,tag t z.2)
def update (M : D) (z : State) : State := (exp (M*z.2),exp (-M*z.1))

theorem carry (t L : H) (z : H × H) :
    update (tag t L) (seed t z) = seed t (step L z) := by
  simp only [update,seed,step,← tag_neg,← tag_mul,tag_exp]

theorem propagate (t L : H) (z : H × H) (n : ℕ) :
    (update (tag t L))^[n] (seed t z) = seed t ((step L)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,carry,Function.iterate_succ_apply']

/-- Rotation about k takes the imaginary i-axis toward j. -/
def tilt (Y : ℝ) : H := ⟨0,0,0,1/(2*Y)⟩
theorem parameter {Y : ℝ} (hy : Y ≠ 0) :
    tag (tilt Y) (param Y) = liftJ (param Y) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change bracket (tilt Y) (param Y) = axisJ
    apply Quaternion.ext <;> simp [bracket,tilt,param,axisJ]
    field_simp
    ring

theorem transport (L x u : H) :
    (liftJ L * box x u).snd = L*u + axisJ*x := by
  rw [DualNumber.snd_mul]
  rfl

theorem plain_cap (t : H) : seed t (1,1) = (plain 1,plain 1) := by
  have h : tag t 1 = plain 1 := by
    apply TrivSqZeroExt.ext
    · rfl
    · change t*1-1*t = 0
      simp
  rw [seed,h]

def painted (Y : ℝ) (z : H × H) (n : ℕ) :=
  (update (liftJ (param Y)))^[n] (seed (tilt Y) z)

theorem recursive_eq {Y : ℝ} (hy : Y ≠ 0) (z : H × H) (n : ℕ) :
    painted Y z n = seed (tilt Y) ((step (param Y))^[n] z) := by
  rw [painted,← parameter hy,propagate]

theorem ordinary {Y : ℝ} (hy : Y ≠ 0) (z : H × H) (n : ℕ) :
    shadow (painted Y z n) = (step (param Y))^[n] z := by
  rw [recursive_eq hy]
  rfl

/-- Only the visible i-component of each dual coefficient is needed. -/
def readJ (Y : ℝ) (x : D) : ℝ := -Y * x.snd.imI

theorem read_tag {Y : ℝ} (hy : Y ≠ 0) (p : H) : readJ Y (tag (tilt Y) p) = p.imJ := by
  simp [readJ,tag,box,bracket,tilt]
  field_simp
  ring

def readFrame (Y : ℝ) (z : State) :=
  (z.1.fst.re,readJ Y z.1,readJ Y z.2)

theorem exact_frame {Y : ℝ} (hy : Y ≠ 0) (z : H × H) (n : ℕ) :
    readFrame Y (painted Y z n) = signedFrame ((step (param Y))^[n] z) := by
  rw [recursive_eq hy]
  simp only [readFrame,seed,read_tag hy]
  rfl

theorem ring {Y : ℝ} (hy : Y ≠ 0) (a b c : ℝ)
    (hf : step (param Y) (point Y a b c) = point Y a b c) (n : ℕ) :
    fromFrame (readFrame Y (painted Y (point Y a b c) n)) = point Y a b c := by
  rw [exact_frame hy,Function.iterate_fixed hf,one_axis]

def colors (Y : ℝ) (z : State) :=
  FieldTarget.CylinderThesis.Triad.paint (readJ Y z.1) (readJ Y z.2)
def signBit (Y : ℝ) (z : State) := bit (readJ Y z.1) (readJ Y z.2)

theorem one_bit_all_times {Y : ℝ} (hy : Y ≠ 0) (a b c u v w : ℝ)
    (hf : step (param Y) (point Y a b c) = point Y a b c)
    (hg : step (param Y) (point Y u v w) = point Y u v w) (n m : ℕ)
    (hr : (painted Y (point Y a b c) n).1.fst.re = (painted Y (point Y u v w) m).1.fst.re)
    (hc : colors Y (painted Y (point Y a b c) n) = colors Y (painted Y (point Y u v w) m))
    (hs : signBit Y (painted Y (point Y a b c) n) ↔ signBit Y (painted Y (point Y u v w) m)) :
    point Y a b c = point Y u v w := by
  simp only [recursive_eq hy,Function.iterate_fixed hf,Function.iterate_fixed hg,
    colors,signBit,seed,read_tag hy] at hr hc hs
  refine dottie_one_bit (param Y) (param Y) _ _ _ _ _ _ _ _ hr hc ?_
  rw [reads_bit,reads_bit]
  exact hs

#print axioms tag_exp
#print axioms recursive_eq
#print axioms ordinary
#print axioms exact_frame
#print axioms ring
#print axioms one_bit_all_times
end FieldTarget.Spire.Recursive
