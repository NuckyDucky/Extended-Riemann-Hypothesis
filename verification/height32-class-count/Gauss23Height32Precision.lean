import Gauss23PrecisePhase
import Discriminant23ThetaScaleDyadic

/-! High-precision port of the historical Gaussian coefficient enclosure.
Directed interval proofs, exp range reduction, and both coefficient soundness
proofs follow the pinned archived sources. Round only the finished coefficients
back to the original 10^24 grid. -/
noncomputable section

namespace FieldTarget.Height32Hi

open Finset Complex
open scoped BigOperators
open private gauss23ThetaCoefficient gauss23_theta_polynomial from DedekindDiscriminant23GaussIntervals
open private gauss23_value_phase from Gauss23SharedCoefficients

def scale : Int := 10^30

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def ceilDiv (n d : Int) : Int := -((-n)/d)

def fromRatio (n d : Int) : Box := ⟨(n*scale)/d, ceilDiv (n*scale) d⟩

def constant (n : Int) : Box := ⟨n*scale, n*scale⟩

def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩

def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩

def sub (a b : Box) : Box := add a (neg b)

def widen (a : Box) (units : Nat) : Box := ⟨a.lo-(units:Int), a.hi+(units:Int)⟩

def divInt (a : Box) (d : Int) : Box := ⟨a.lo/d, ceilDiv a.hi d⟩

def mul (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) / scale, ceilDiv (max (max ll lh) (max hl hh)) scale⟩

/-- Enclose the quotient when the numerator is nonnegative and the denominator is positive. -/
def divPositive (a b : Box) : Box :=
  ⟨(a.lo*scale)/b.hi, ceilDiv (a.hi*scale) b.lo⟩

def nonnegative (a : Box) : Box := ⟨max 0 a.lo, a.hi⟩

def horner (x : Box) : List Box → Box
  | [] => constant 0
  | a::as => add a (mul x (horner x as))

def coefficients (f : Nat → Box) (start : Nat) : Nat → List Box
  | 0 => []
  | n+1 => f start :: coefficients f (start+1) n

def squareSteps : Nat → Box → Box
  | 0, a => a
  | n+1, a => let r := squareSteps n a; mul r r

def Contains (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ (a.hi:ℝ)

private theorem scale_int_pos : 0 < scale := by decide +kernel

theorem scale_pos : (0:ℝ) < scale := by exact_mod_cast scale_int_pos

private theorem floor_le (n : Int) {d : Int} (hd : 0 < d) :
    ((n/d:Int):ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast Int.ediv_mul_le n hd.ne'

private theorem le_ceiling (n : Int) {d : Int} (hd : 0 < d) :
    (n:ℝ)/(d:ℝ) ≤ (ceilDiv n d:ℝ) := by
  have h := floor_le (-n) hd
  simp only [ceilDiv, Int.cast_neg]
  simpa only [Int.cast_neg, neg_div, neg_neg] using neg_le_neg h

theorem ratio_contains (n : Int) {d : Int} (hd : 0 < d) :
    Contains (fromRatio n d) ((n:ℝ)/(d:ℝ)) := by
  have h : ((n*scale:Int):ℝ)/(d:ℝ) = (scale:ℝ)*((n:ℝ)/(d:ℝ)) := by
    push_cast
    ring
  unfold Contains fromRatio
  rw [← h]
  exact ⟨floor_le _ hd, le_ceiling _ hd⟩

theorem constant_contains (n : Int) : Contains (constant n) (n:ℝ) := by
  simp [Contains, constant, mul_comm]

theorem add_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x+y) := by
  simpa only [Contains, add, Int.cast_add, mul_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem neg_contains {a : Box} {x : ℝ} (h : Contains a x) :
    Contains (neg a) (-x) := by
  simpa only [Contains, neg, Int.cast_neg, mul_neg] using
    And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem sub_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (sub a b) (x-y) := by
  simpa only [sub, sub_eq_add_neg] using add_contains hx (neg_contains hy)

theorem widen_contains {a : Box} {x y : ℝ} {units : Nat} (h : Contains a x)
    (he : |y-x| ≤ (units:ℝ)/(scale:ℝ)) : Contains (widen a units) y := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hs : (scale:ℝ)*((units:ℝ)/(scale:ℝ)) = (units:ℝ) := by field_simp [scale_pos.ne']
  have hpl := mul_le_mul_of_nonneg_left hl scale_pos.le
  have hpu := mul_le_mul_of_nonneg_left hu scale_pos.le
  obtain ⟨ha,hb⟩ := h
  simp only [mul_neg, hs, mul_sub] at hpl hpu
  simp only [Contains, widen, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  exact ⟨by linarith only [ha,hpl], by linarith only [hb,hpu]⟩

theorem divInt_contains {a : Box} {x : ℝ} {d : Int} (h : Contains a x) (hd : 0 < d) :
    Contains (divInt a d) (x/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold Contains divInt
  rw [← mul_div_assoc]
  exact ⟨(floor_le _ hd).trans (div_le_div_of_nonneg_right h.1 hd'.le),
    (div_le_div_of_nonneg_right h.2 hd'.le).trans (le_ceiling _ hd)⟩

private theorem one_side {a b x v l u : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (ha : l ≤ v*a ∧ v*a ≤ u) (hb : l ≤ v*b ∧ v*b ≤ u) :
    l ≤ v*x ∧ v*x ≤ u := by
  by_cases hv : 0 ≤ v
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hx.1 hv),
      (mul_le_mul_of_nonneg_left hx.2 hv).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hv)),
      (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge hv)).trans ha.2⟩

private theorem corners {a b c d x y l u : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : l ≤ a*c ∧ a*c ≤ u) (had : l ≤ a*d ∧ a*d ≤ u)
    (hbc : l ≤ b*c ∧ b*c ≤ u) (hbd : l ≤ b*d ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have hc := one_side hx (v := c) (by simpa only [mul_comm c a] using hac)
    (by simpa only [mul_comm c b] using hbc)
  have hd := one_side hx (v := d) (by simpa only [mul_comm d a] using had)
    (by simpa only [mul_comm d b] using hbd)
  exact one_side hy (by simpa only [mul_comm x c] using hc) (by simpa only [mul_comm x d] using hd)

theorem mul_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (mul a b) (x*y) := by
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  let l := min (min ll lh) (min hl hh)
  let u := max (max ll lh) (max hl hh)
  have hll : (l:ℝ) ≤ (a.lo:ℝ)*(b.lo:ℝ) ∧ (a.lo:ℝ)*(b.lo:ℝ) ≤ (u:ℝ) := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (min_le_left (min ll lh) (min hl hh)).trans (min_le_left ll lh)
    · exact_mod_cast (le_max_left ll lh).trans (le_max_left (max ll lh) (max hl hh))
  have hlh : (l:ℝ) ≤ (a.lo:ℝ)*(b.hi:ℝ) ∧ (a.lo:ℝ)*(b.hi:ℝ) ≤ (u:ℝ) := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (min_le_left (min ll lh) (min hl hh)).trans (min_le_right ll lh)
    · exact_mod_cast (le_max_right ll lh).trans (le_max_left (max ll lh) (max hl hh))
  have hhl : (l:ℝ) ≤ (a.hi:ℝ)*(b.lo:ℝ) ∧ (a.hi:ℝ)*(b.lo:ℝ) ≤ (u:ℝ) := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (min_le_right (min ll lh) (min hl hh)).trans (min_le_left hl hh)
    · exact_mod_cast (le_max_left hl hh).trans (le_max_right (max ll lh) (max hl hh))
  have hhh : (l:ℝ) ≤ (a.hi:ℝ)*(b.hi:ℝ) ∧ (a.hi:ℝ)*(b.hi:ℝ) ≤ (u:ℝ) := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (min_le_right (min ll lh) (min hl hh)).trans (min_le_right hl hh)
    · exact_mod_cast (le_max_right hl hh).trans (le_max_right (max ll lh) (max hl hh))
  obtain ⟨hL,hU⟩ := corners hx hy hll hlh hhl hhh
  have hcancel : ((scale:ℝ)*x*((scale:ℝ)*y))/(scale:ℝ) = (scale:ℝ)*(x*y) := by
    apply (div_eq_iff scale_pos.ne').mpr
    ring
  change ((l/scale:Int):ℝ) ≤ (scale:ℝ)*(x*y) ∧
    (scale:ℝ)*(x*y) ≤ (ceilDiv u scale:ℝ)
  rw [← hcancel]
  exact ⟨(floor_le _ scale_int_pos).trans (div_le_div_of_nonneg_right hL scale_pos.le),
    (div_le_div_of_nonneg_right hU scale_pos.le).trans (le_ceiling _ scale_int_pos)⟩

theorem nonnegative_contains {a : Box} {x : ℝ} (h : Contains a x) (hx : 0 ≤ x) :
    Contains (nonnegative a) x := by
  change ((max 0 a.lo:Int):ℝ) ≤ (scale:ℝ)*x ∧ (scale:ℝ)*x ≤ (a.hi:ℝ)
  rw [Int.cast_max, Int.cast_zero, max_le_iff]
  exact ⟨⟨mul_nonneg scale_pos.le hx,h.1⟩,h.2⟩

theorem divPositive_contains {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y)
    (ha : 0 ≤ a.lo) (hb : 0 < b.lo) : Contains (divPositive a b) (x/y) := by
  have ha' : (0:ℝ) ≤ a.lo := by exact_mod_cast ha
  have hb' : (0:ℝ) < b.lo := by exact_mod_cast hb
  have hY := hb'.trans_le hy.1
  have hbhi : 0 < b.hi := by exact_mod_cast hY.trans_le hy.2
  have hcancel : ((scale:ℝ)*x*(scale:ℝ))/((scale:ℝ)*y) = (scale:ℝ)*(x/y) := by
    have hy' : 0 < y := pos_of_mul_pos_right hY scale_pos.le
    rw [← mul_div_assoc (scale : ℝ) x y]
    apply (div_eq_div_iff (mul_pos scale_pos hy').ne' hy'.ne').mpr
    ring
  change (((a.lo*scale)/b.hi:Int):ℝ) ≤ (scale:ℝ)*(x/y) ∧
    (scale:ℝ)*(x/y) ≤ (ceilDiv (a.hi*scale) b.lo:ℝ)
  rw [← hcancel]
  constructor
  · apply (floor_le _ hbhi).trans
    push_cast
    refine (div_le_div_of_nonneg_left (mul_nonneg ha' scale_pos.le) hY hy.2).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1 scale_pos.le) hY.le
  · apply le_trans _ (le_ceiling _ hb)
    push_cast
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.2 scale_pos.le) hY.le).trans ?_
    have hnonneg : (0:ℝ) ≤ a.hi := ha'.trans (hx.1.trans hx.2)
    exact div_le_div_of_nonneg_left (mul_nonneg hnonneg scale_pos.le) hb' hy.1

theorem horner_contains {a : Box} {x : ℝ} (hx : Contains a x)
    (f : Nat → Box) (c : Nat → ℝ) (hc : ∀ k, Contains (f k) (c k)) (start n : Nat) :
    Contains (horner a (coefficients f start n))
      (∑ k ∈ Finset.range n, c (start+k)*x^k) := by
  induction n generalizing start with
  | zero =>
    simpa only [coefficients, horner, Finset.range_zero, Finset.sum_empty, Int.cast_zero] using constant_contains 0
  | succ n ih =>
    have hs := add_contains (hc start) (mul_contains hx (ih (start+1)))
    change Contains (add (f start) (mul a (horner a (coefficients f (start+1) n)))) _
    convert hs using 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm (c start)]
    refine congrArg (· + c start) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Nat.add_right_comm start 1 i, Nat.add_assoc, pow_succ]
    ring

theorem squareSteps_contains {a : Box} {x : ℝ} (h : Contains a x) (n : Nat) :
    Contains (squareSteps n a) (x^(2^n : Nat)) := by
  induction n with
  | zero => simpa only [squareSteps, pow_zero, pow_one] using h
  | succ n ih =>
    simpa only [squareSteps, pow_succ (2:Nat), pow_mul, pow_two (x^(2^n : Nat))]
      using mul_contains ih ih

private def expCoefficient (k : Nat) : Box := fromRatio 1 (k.factorial : ℤ)
def expSmall (a : Box) : Box := widen (horner a (coefficients expCoefficient 0 32)) 1
def expFixed (a : Box) : Box := squareSteps 7 (expSmall (divInt a 128))

private theorem exp_coefficient_contains (k : Nat) :
    Contains (expCoefficient k) (1/(k.factorial:ℝ)) := by
  have hk : (0:Int) < (k.factorial:Int) := by exact_mod_cast Nat.factorial_pos k
  simpa only [expCoefficient, Int.cast_one, Int.cast_natCast] using ratio_contains 1 hk
private theorem tail32 {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    r^32 * ((33:ℝ)/(Nat.factorial 32*32)) ≤ 1/(scale:ℝ) := by
  have hp : r^32 ≤ 1 := by simpa using pow_le_pow_left₀ hr hr1 32
  calc
    _ ≤ 1 * ((33:ℝ)/(Nat.factorial 32*32)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by norm_num [scale, Nat.factorial]

private theorem expSmall_contains {a : Box} {x : ℝ} (hx : Contains a x) (h1 : |x| ≤ 1) :
    Contains (expSmall a) (Real.exp x) := by
  have h := horner_contains hx expCoefficient (fun k => 1/(k.factorial:ℝ))
    exp_coefficient_contains 0 32
  have e := (Real.exp_bound h1 (n := 32) (by decide)).trans (tail32 (abs_nonneg x) h1)
  have hsum : (∑ k ∈ Finset.range 32, (1/(k.factorial:ℝ))*x^k) =
      ∑ k ∈ Finset.range 32, x^k/(k.factorial:ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [Nat.zero_add] at h
  rw [hsum] at h
  exact widen_contains h (units := 1) (by simpa only [Nat.cast_one] using e)

theorem expFixed_contains {a : Box} {x : ℝ} (hx : Contains a x) (h : |x| ≤ 128) :
    Contains (expFixed a) (Real.exp x) := by
  have h1 : |x/128| ≤ (1:ℝ) := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 128 by norm_num), div_le_one (by norm_num)]
    exact h
  have hb : Contains (divInt a 128) (x/128) := by
    simpa only [Int.cast_ofNat] using divInt_contains hx (d := 128) (by decide)
  have hs := squareSteps_contains (expSmall_contains hb h1) 7
  have he : (Real.exp (x/128))^(2^7 : Nat) = Real.exp x := by
    rw [show (2:Nat)^7 = 128 by decide, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rwa [he] at hs

structure ComplexBox where
  re : Box
  im : Box
  deriving DecidableEq, Repr

namespace ComplexBox


def Contains (box : ComplexBox) (z : ℂ) : Prop :=
  Height32Hi.Contains box.re z.re ∧ Height32Hi.Contains box.im z.im

def real (a : Box) : ComplexBox := ⟨a, constant 0⟩

def zero : ComplexBox := real (constant 0)

def add (a b : ComplexBox) : ComplexBox :=
  ⟨Height32Hi.add a.re b.re, Height32Hi.add a.im b.im⟩
theorem real_contains {a : Box} {x : ℝ} (hx : Height32Hi.Contains a x) :
    Contains (real a) (x : ℂ) :=
  ⟨by simpa only [real, Complex.ofReal_re] using hx,
    by simpa only [real, Complex.ofReal_im, Int.cast_zero] using constant_contains 0⟩

theorem zero_contains : Contains zero (0 : ℂ) := by
  simpa only [zero, Int.cast_zero, Complex.ofReal_zero] using real_contains (constant_contains 0)

theorem add_contains {a b : ComplexBox} {z w : ℂ} (hz : Contains a z) (hw : Contains b w) :
    Contains (add a b) (z + w) :=
  ⟨by simpa only [add, Complex.add_re] using Height32Hi.add_contains hz.1 hw.1,
    by simpa only [add, Complex.add_im] using Height32Hi.add_contains hz.2 hw.2⟩
def sumRange (f : ℕ → ComplexBox) : ℕ → ComplexBox
  | 0 => zero
  | n + 1 => add (sumRange f n) (f n)

theorem sumRange_contains (f : ℕ → ComplexBox) (c : ℕ → ℂ)
    {n : ℕ} (hc : ∀ k < n, Contains (f k) (c k)) :
    Contains (sumRange f n) (∑ k ∈ Finset.range n, c k) := by
  induction n with
  | zero => simpa only [sumRange, Finset.range_zero, Finset.sum_empty] using zero_contains
  | succ n ih =>
    rw [sumRange, Finset.sum_range_succ]
    exact add_contains (ih fun k hk ↦ hc k (hk.trans n.lt_succ_self)) (hc n n.lt_succ_self)


end ComplexBox

def nodeBox (j : Fin 16) (i : Fin 24) : Box :=
  fromRatio (gauss23NodeNumerator j i) gauss23NodeDenominator

theorem nodeBox_contains (j : Fin 16) (i : Fin 24) :
    Contains (nodeBox j i) (gauss23LogNode j i) :=
  ratio_contains _ (by norm_num [gauss23NodeDenominator, gauss24Denominator])

def thetaScaleBox : Box := ⟨(fromRatio 445815737633141664182226312842035173730 (2^128)).lo,
  (fromRatio 445815737633141664182226312842035173731 (2^128)).hi⟩

theorem thetaScaleBox_contains : Contains thetaScaleBox discriminant23ThetaScale := by
  unfold Contains thetaScaleBox fromRatio ceilDiv scale
  norm_num
  obtain ⟨hL, hU⟩ := discriminant23_thetaScale_dyadic_128
  constructor <;> linarith only [hL, hU]

def gauss23ThetaPolynomialBox (q : Box) : Box :=
  horner q (coefficients (fun k ↦ constant (gauss23ThetaCoefficient k)) 0 65)

private theorem gauss23_thetaPolynomialBox_contains {q : Box} {x : ℝ} (h : Contains q x) :
    Contains (gauss23ThetaPolynomialBox q) (discriminant23CharacterPolynomialUpTo 64 x) := by
  rw [gauss23_theta_polynomial]
  simpa only [gauss23ThetaPolynomialBox, Nat.zero_add] using horner_contains h
    (fun k ↦ constant (gauss23ThetaCoefficient k)) (fun k ↦ (gauss23ThetaCoefficient k : ℝ))
    (fun _ ↦ constant_contains _) 0 65
def gauss23WeightBox (i : Fin 24) : Box :=
  fromRatio (gauss24Pair i).2 gauss23NodeDenominator

theorem gauss23_weightBox_contains (i : Fin 24) : Contains (gauss23WeightBox i) (gauss23LogWeight i) := by
  have hD : (0 : ℝ) < (gauss24Denominator : ℝ) := by norm_num [gauss24Denominator]
  have hw : gauss23LogWeight i = ((gauss24Pair i).2 : ℝ) / (gauss23NodeDenominator : ℝ) := by
    unfold gauss23LogWeight gauss24Weight gauss23NodeDenominator
    push_cast
    field_simp [hD.ne']
  rw [hw]
  exact ratio_contains (gauss24Pair i).2
    (by norm_num [gauss23NodeDenominator, gauss24Denominator])
def gauss23AmplitudeBox (j : Fin 16) (i : Fin 24) : Box :=
  let half := expFixed (divInt (nodeBox j i) 2)
  let heat := expFixed (neg (mul thetaScaleBox (mul half half)))
  mul (mul (gauss23WeightBox i) half) (gauss23ThetaPolynomialBox heat)

theorem gauss23_amplitudeBox_contains (j : Fin 16) (i : Fin 24) :
    Contains (gauss23AmplitudeBox j i) (gauss23Amplitude j i) := by
  let u := gauss23LogNode j i
  obtain ⟨hu₀, hu₁⟩ := gauss23_node_limits j i
  have hhalf : |u / 2| ≤ 128 :=
    abs_le.mpr ⟨by dsimp [u]; linarith only [hu₀], by dsimp [u]; linarith only [hu₁]⟩
  have hH : Contains (divInt (nodeBox j i) 2) (u / 2) := by
    simpa only [u, Int.cast_ofNat] using
      divInt_contains (nodeBox_contains j i) (by norm_num : (0 : ℤ) < 2)
  have hE := expFixed_contains hH hhalf
  have huE : Contains (mul (expFixed (divInt (nodeBox j i) 2))
        (expFixed (divInt (nodeBox j i) 2))) (Real.exp u) := by
    have h := mul_contains hE hE
    rwa [← Real.exp_add, show u / 2 + u / 2 = u by ring] at h
  have hp := discriminant23_thetaScale_interval
  have hue : Real.exp u ≤ 81 := by
    refine (Real.exp_le_exp.mpr hu₁).trans ?_
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 4).trans (by norm_num)
  have hHeat : |-(discriminant23ThetaScale * Real.exp u)| ≤ 128 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by linarith only [hp.1]) (Real.exp_nonneg _))]
    exact (mul_le_mul hp.2 hue (Real.exp_nonneg _) (by norm_num)).trans (by norm_num)
  have hh := expFixed_contains (neg_contains (mul_contains thetaScaleBox_contains huE)) hHeat
  have h := mul_contains (mul_contains (gauss23_weightBox_contains i) hE) (gauss23_thetaPolynomialBox_contains hh)
  simpa only [gauss23AmplitudeBox, gauss23Amplitude, u, neg_mul] using h

private def phaseNumerator (m : ℕ) (j : Fin 16) (i : Fin 24) : GaussianInt :=
  ⟨0, (m : ℤ) * gauss23NodeNumerator j i⟩

private def phaseDenominator : ℕ := 8 * 10 ^ 30

private def phaseScale : ℕ := 2 ^ 192

private def phaseValue (m : ℕ) (j : Fin 16) (i : Fin 24) : GaussianInt :=
  gaussianFixedPointExpFast (phaseNumerator m j i) phaseDenominator phaseScale 9 40

def gauss23PrecisePhaseBox (m : ℕ) (j : Fin 16) (i : Fin 24) : ComplexBox :=
  let a := phaseValue m j i
  ⟨widen (fromRatio a.re phaseScale) 1, widen (fromRatio a.im phaseScale) 1⟩

private theorem phaseInput (m : ℕ) (j : Fin 16) (i : Fin 24) :
    gaussianScaled (phaseNumerator m j i) phaseDenominator =
      (((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I := by
  unfold phaseDenominator phaseNumerator gauss23LogNode gauss23NodeDenominator gauss24Denominator
    gaussianScaled
  simp only [GaussianInt.toComplex_def', Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  ring

set_option exponentiation.threshold 512 in
theorem gauss23_precisePhaseBox_contains {m : ℕ} (hm : m ≤ 64) (j : Fin 16) (i : Fin 24) :
    ComplexBox.Contains (gauss23PrecisePhaseBox m j i)
      (Complex.exp ((((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I)) := by
  have hDen : 0 < phaseDenominator := by norm_num [phaseDenominator]
  have hScale : 0 < phaseScale := by norm_num [phaseScale]
  have hR : (gaussianScaled (phaseNumerator m j i) phaseDenominator).re ≤ 0 := by
    rw [phaseInput]
    norm_num [Complex.mul_re]
  have hSmall : ‖gaussianScaled (phaseNumerator m j i) (phaseDenominator * 2 ^ 9)‖ ≤ 1 / 2 := by
    rw [show gaussianScaled (phaseNumerator m j i) (phaseDenominator * 2 ^ 9) =
        gaussianScaled (phaseNumerator m j i) phaseDenominator / (2 : ℂ) ^ 9 by
      simp only [gaussianScaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]]
    rw [phaseInput, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_ofNat]
    have hM : (m : ℝ) ≤ 64 := by exact_mod_cast hm
    have ⟨hlo, hhi⟩ := gauss23_node_limits j i
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlo)]
    have h := mul_le_mul hM hhi hlo (by norm_num : (0 : ℝ) ≤ 64)
    norm_num at h ⊢
    linarith only [h]
  have h := norm_exp_sub_gaussianFixedPointExp (phaseNumerator m j i) hDen hScale 9 40 hR hSmall
    (by norm_num [phaseScale, Nat.factorial])
  rw [phaseInput, ← gaussianFixedPointExpFast_eq] at h
  have hErr : ‖Complex.exp ((((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I) -
      gaussianScaled (phaseValue m j i) phaseScale‖ ≤ 1 / (scale : ℝ) :=
    h.trans (by norm_num [phaseScale, scale, Nat.factorial])
  have hRead (a : GaussianInt) : gaussianScaled a phaseScale =
      (((a.re : ℝ) / (phaseScale : ℝ) : ℝ) : ℂ) +
        (((a.im : ℝ) / (phaseScale : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [gaussianScaled, GaussianInt.toComplex_def, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  have hRe := (Complex.abs_re_le_norm _).trans hErr
  have hIm := (Complex.abs_im_le_norm _).trans hErr
  rw [hRead] at hRe hIm
  have hScale' : 0 < (phaseScale : ℤ) := by exact_mod_cast hScale
  constructor
  · apply widen_contains (ratio_contains (phaseValue m j i).re hScale')
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, neg_zero, add_zero, Int.cast_natCast, Nat.cast_one] using hRe
  · apply widen_contains (ratio_contains (phaseValue m j i).im hScale')
    simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_im, zero_add, Int.cast_natCast, Nat.cast_one] using hIm

def WeightContains (t : ℝ) (w : Box × Box) (j : Fin 16) (i : Fin 24) : Prop :=
  Contains w.1 (2 * gauss23Amplitude j i * Real.cos (t * gauss23LogNode j i)) ∧
  Contains w.2 (2 * gauss23Amplitude j i * Real.sin (t * gauss23LogNode j i))

def gauss23PreciseWeightBox (m : ℕ) (j : Fin 16) (i : Fin 24) : Box × Box :=
  let amplitude := mul (constant 2) (gauss23AmplitudeBox j i)
  let phase := gauss23PrecisePhaseBox m j i
  (mul amplitude phase.re, mul amplitude phase.im)

theorem gauss23_preciseWeightBox_contains {m : ℕ} (hm : m ≤ 64) (j : Fin 16) (i : Fin 24) :
    WeightContains (m : ℝ) (gauss23PreciseWeightBox m j i) j i := by
  have ha : Contains (gauss23AmplitudeBox j i) (gauss23Amplitude j i) := gauss23_amplitudeBox_contains j i
  have hPhase := gauss23_precisePhaseBox_contains hm j i
  have hRe := hPhase.1
  have hIm := hPhase.2
  rw [Complex.exp_ofReal_mul_I_re] at hRe
  rw [Complex.exp_ofReal_mul_I_im] at hIm
  have hAmplitude := mul_contains (constant_contains 2) ha
  exact ⟨mul_contains hAmplitude hRe, mul_contains hAmplitude hIm⟩

private def exactScaledNodePower (j : Fin 16) (i : Fin 24) (k : ℕ) : Box :=
  fromRatio (gauss23NodeNumerator j i ^ k) (gauss23NodeDenominator ^ k * (k.factorial : ℤ))

private theorem exactScaledNodePower_contains (j : Fin 16) (i : Fin 24) (k : ℕ) :
    Contains (exactScaledNodePower j i k) (gauss23LogNode j i ^ k / (k.factorial : ℝ)) := by
  have hD : 0 < gauss23NodeDenominator := by norm_num [gauss23NodeDenominator, gauss24Denominator]
  have hF : (0 : ℤ) < (k.factorial : ℤ) := by positivity
  have h := ratio_contains (gauss23NodeNumerator j i ^ k) (mul_pos (pow_pos hD k) hF)
  dsimp only [exactScaledNodePower, gauss23LogNode]
  push_cast at h
  simpa only [div_pow, div_div] using h
private def valueSampleBox (p : Box × Box) (j : Fin 16) (i : Fin 24) (k : ℕ) : ComplexBox :=
  let power := exactScaledNodePower j i k
  if k % 2 = 0 then ComplexBox.real (mul p.1 power)
  else ⟨constant 0, mul p.2 power⟩

private theorem valueSampleBox_contains (t : ℝ) (k j : ℕ) (i : Fin 24)
    {weights : Box × Box} (hw : WeightContains t weights (Fin.ofNat 16 j) i) :
    let p := (j, i)
    ComplexBox.Contains (valueSampleBox weights (Fin.ofNat 16 j) i k)
      ((gauss23CenteredPlus false t p + (-1 : ℂ) ^ k * gauss23CenteredMinus false t p) *
        (gauss23CenteredNode p : ℂ) ^ k / (k.factorial : ℂ)) := by
  dsimp only
  rw [gauss23_value_phase]
  have hp := exactScaledNodePower_contains (Fin.ofNat 16 j) i k
  unfold valueSampleBox
  split_ifs with hk
  · convert ComplexBox.real_contains (mul_contains hw.1 hp) using 1
    simp only [gauss23CenteredAmplitude, gauss23CenteredNode]
    push_cast
    ring
  · have h := mul_contains hw.2 hp
    have he :
        ((2 * gauss23CenteredAmplitude (j, i) *
            Real.sin (t * gauss23CenteredNode (j, i)) : ℝ) : ℂ) * Complex.I *
            (gauss23CenteredNode (j, i) : ℂ) ^ k / (k.factorial : ℂ) =
          ((2 * gauss23Amplitude (Fin.ofNat 16 j) i *
            Real.sin (t * gauss23LogNode (Fin.ofNat 16 j) i) *
            (gauss23LogNode (Fin.ofNat 16 j) i ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [gauss23CenteredAmplitude, gauss23CenteredNode]
      push_cast
      ring
    rw [he]
    constructor
    · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, Int.cast_zero] using constant_contains 0
    · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, zero_mul, add_zero] using h

def gauss23SharedValueCoefficient (weights : Fin 16 → Fin 24 → Box × Box) (k : ℕ) : ComplexBox :=
  ComplexBox.sumRange (fun j ↦ ComplexBox.sumRange (fun i ↦
    let j' := Fin.ofNat 16 j
    let i' := Fin.ofNat 24 i
    valueSampleBox (weights j' i') j' i' k) 24) 16

theorem gauss23_sharedValueCoefficient_contains (weights : Fin 16 → Fin 24 → Box × Box)
    (t : ℝ) (hWeights : ∀ j i, WeightContains t (weights j i) j i) (k : ℕ) :
    ComplexBox.Contains (gauss23SharedValueCoefficient weights k)
      (gauss23CenteredCoeff false t k) := by
  unfold gauss23SharedValueCoefficient gauss23CenteredCoeff centeredExponentialSumCoeff gauss23CenteredNodes
  rw [Finset.sum_product]
  apply ComplexBox.sumRange_contains
  intro j _
  let f (i : Fin 24) :=
    (gauss23CenteredPlus false t (j, i) +
      (-1 : ℂ) ^ k * gauss23CenteredMinus false t (j, i)) *
      (gauss23CenteredNode (j, i) : ℂ) ^ k / (k.factorial : ℂ)
  change ComplexBox.Contains _ (∑ i : Fin 24, f i)
  have hsum : (∑ i : Fin 24, f i) = ∑ n ∈ Finset.range 24, f (Fin.ofNat 24 n) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ f (Fin.ofNat 24 n))]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Fin.ofNat 24 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  rw [hsum]
  apply ComplexBox.sumRange_contains
  intro i _
  exact valueSampleBox_contains t k j (Fin.ofNat 24 i) (hWeights _ _)

abbrev Old := DottieOriented.NativeSpectrum.MellinFixed.Box
abbrev OldComplex := DottieOriented.NativeSpectrum.MellinFixed.ComplexBox

def roundBox (b : Box) : Old := ⟨b.lo / 10^6, ceilDiv b.hi (10^6)⟩

theorem roundBox_contains {b : Box} {x : ℝ} (h : Contains b x) :
    DottieOriented.NativeSpectrum.MellinFixed.Contains (roundBox b) x := by
  obtain ⟨hlo, hhi⟩ := h
  unfold DottieOriented.NativeSpectrum.MellinFixed.Contains roundBox
  have hl := floor_le b.lo (d := 10^6) (by norm_num)
  have hu := le_ceiling b.hi (d := 10^6) (by norm_num)
  norm_num [scale, DottieOriented.NativeSpectrum.MellinFixed.scale] at hlo hhi hl hu ⊢
  exact ⟨by linarith only [hlo, hl], by linarith only [hhi, hu]⟩

def roundComplex (b : ComplexBox) : OldComplex := ⟨roundBox b.re, roundBox b.im⟩

theorem roundValue_contains {m : ℕ} (hm : m ≤ 64)
    (weights : Fin 16 → Fin 24 → Box × Box)
    (hw : ∀ j i, weights j i = gauss23PreciseWeightBox m j i) (k : ℕ) :
    DottieOriented.NativeSpectrum.MellinFixed.ComplexBox.Contains
      (roundComplex (gauss23SharedValueCoefficient weights k)) (gauss23CenteredCoeff false (m : ℝ) k) := by
  have h := gauss23_sharedValueCoefficient_contains weights (m : ℝ)
    (fun j i => by rw [hw]; exact gauss23_preciseWeightBox_contains hm j i) k
  exact ⟨roundBox_contains h.1, roundBox_contains h.2⟩

end FieldTarget.Height32Hi

#print axioms FieldTarget.Height32Hi.roundValue_contains
