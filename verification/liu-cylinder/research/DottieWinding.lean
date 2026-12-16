import HigherCircles
import DottieMarks
import Mathlib.Analysis.Normed.Algebra.DualNumber

/-!
An initial square-zero perturbation of the common parameter, followed
by ordinary unmarked parameters acting on the evolving dual states.
The independent integers label two incoming logarithm sheets at one
step. The later injectivity statements compare a shared ordinary landing.
-/
noncomputable section
namespace FieldTarget.Spire.Wind
open NormedSpace
open scoped DualNumber
abbrev D := DualNumber H

def box (x u : H) : D := ⟨x,u⟩
def paint (x : H) : D := box x x

theorem input (x : H) : paint x = (1 + ε : D) * plain x := by
  apply TrivSqZeroExt.ext
  · change x = (1+0)*x
    simp
  · rw [DualNumber.snd_mul]
    change x = (1+0)*0 + (0+1)*x
    simp

theorem dual_exp (x u : H) (h : u*x = x*u) :
    exp (box x u) = box (exp x) (exp x*u) := by
  refine (TrivSqZeroExt.exp_def_of_smul_comm (box x u) h).trans ?_
  apply TrivSqZeroExt.ext
  · change exp x + 0 = exp x
    simp
  · change 0 + exp x*u = exp x*u
    simp

def read (v : D) : H := v.fst⁻¹ * v.snd

theorem recover (x : H) : read (exp (paint x)) = x := by
  rw [paint,dual_exp x x rfl]
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  exact inv_mul_cancel_left₀ (isUnit_exp x).ne_zero x

theorem fixed_scalar (x : H) : exp (plain x + ε) = paint (exp x) := by
  have he : plain x + ε = box x 1 := by
    apply TrivSqZeroExt.ext
    · exact add_zero x
    · exact zero_add 1
  rw [he,dual_exp x 1 (by simp),mul_one]
  rfl

def lifted (L : H) (z : H × H) : D × D :=
  (exp (paint L * plain z.2), exp (-paint L * plain z.1))

theorem prod_paint (L q : H) : paint L * plain q = paint (L*q) := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change L*0+L*q = L*q
    simp

theorem swap (L : H) (z : H × H) :
    lifted L z = (exp (paint (L*z.2)),exp (paint (-L*z.1))) := by
  rw [lifted,prod_paint,show -paint L = paint (-L) by rfl,prod_paint]

theorem ordinary (L : H) (z : H × H) :
    ((lifted L z).1.fst,(lifted L z).2.fst) = step L z := by
  rw [swap]
  simp only [paint,dual_exp _ _ rfl]
  rfl

def undo (L : H) (v : D × D) := ((-L)⁻¹ * read v.2,L⁻¹ * read v.1)

theorem undo_lifted {L : H} (h : L ≠ 0) (z : H × H) : undo L (lifted L z) = z := by
  rw [undo,swap]
  simp only [recover,inv_mul_cancel_left₀ h,inv_mul_cancel_left₀ (neg_ne_zero.mpr h)]


/-- The axis and zero angle specify the chosen sheet convention. -/
def turns (r : ℝ) (u x : H) : ℝ :=
  (u.imI*x.imI + u.imJ*x.imJ + u.imK*x.imK - r)/(2*Real.pi)

def sheet (a r : ℝ) (u : H) (m : ℤ) : H :=
  ⟨a,(r+m*(2*Real.pi))*u.imI,(r+m*(2*Real.pi))*u.imJ,(r+m*(2*Real.pi))*u.imK⟩

theorem signed_turns (a r : ℝ) (u : H) (m : ℤ)
    (hu : u.imI^2 + u.imJ^2 + u.imK^2 = 1) :
    turns r u (read (exp (paint (sheet a r u m)))) = (m:ℝ) := by
  rw [recover]
  unfold turns sheet
  simp only
  rw [div_eq_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)]
  linear_combination (r + (m:ℝ)*(2*Real.pi))*hu

/-- One measurement of the ordered pair. Input turns are in P,Q order. -/
def count (r : ℝ) (u v : H) (pair : D × D) :=
  (turns r v (read pair.2),turns r u (read pair.1))

theorem independent (L : H) (z : H × H) (a b r : ℝ) (u v : H) (m n : ℤ)
    (hu : u.imI^2 + u.imJ^2 + u.imK^2 = 1)
    (hv : v.imI^2 + v.imJ^2 + v.imK^2 = 1)
    (hp : -L*z.1 = sheet b r v m) (hq : L*z.2 = sheet a r u n) :
    count r u v (lifted L z) = ((m:ℝ),(n:ℝ)) := by
  rw [count,swap,hp,hq]
  exact Prod.ext (signed_turns b r v m hv) (signed_turns a r u n hu)

theorem project (x : D) : (exp x).fst = exp x.fst := by
  let +nondep : NormedAlgebra ℚ D := .restrictScalars ℚ ℝ D
  exact map_exp (TrivSqZeroExt.fstHom ℚ H H) TrivSqZeroExt.continuous_fst x

theorem tag_comm (x u : H) :
    let s := (exp (box x u)).snd
    x*s+u*exp x = exp x*u+s*x := by
  intro s
  have h := congrArg TrivSqZeroExt.snd (Commute.refl (box x u)).exp_right.eq
  rw [DualNumber.snd_mul,DualNumber.snd_mul,project] at h
  exact h

def bracket (x t : H) := x*t-t*x

theorem bracket_im (x t : H) : bracket x.im t = bracket x t := by
  unfold bracket
  apply Quaternion.ext <;> simp <;> ring

def rate (x : H) := exp x.re * (Real.sin ‖x.im‖ / ‖x.im‖)

theorem bracket_tag (x u : H) :
    bracket (exp x) (exp (box x u)).snd = rate x • bracket (exp x) u := by
  let s := (exp (box x u)).snd
  have he : bracket x s = bracket (exp x) u := by
    unfold bracket
    have q : x*s+u*exp x = exp x*u+s*x := tag_comm x u
    exact sub_eq_sub_iff_add_eq_add.mpr q
  change bracket (exp x) s = _
  rw [← bracket_im,Quaternion.im_exp,← he,← bracket_im x s]
  unfold bracket rate
  rw [smul_mul_assoc,mul_smul_comm,smul_sub]

/-- A single additive mark, chosen independently of x. -/
theorem fixed_mark (x y u : H) (h : exp (box x u) = exp (box y u))
    (hu : bracket (exp x) u ≠ 0) : x = y := by
  have e : exp x = exp y := (project (box x u)).symm.trans
    ((congrArg TrivSqZeroExt.fst h).trans (project (box y u)))
  have he := bracket_tag y u
  rw [← h,← e,bracket_tag] at he
  have eq : rate x = rate y := smul_left_injective ℝ hu he
  have hn : rate x ≠ 0 := by
    intro hz
    apply hu
    rw [← bracket_im,Quaternion.im_exp,← show rate x = exp x.re * (Real.sin ‖x.im‖ / ‖x.im‖) from rfl,hz,zero_smul]
    simp [bracket]
  have hi := congrArg Quaternion.im e
  rw [Quaternion.im_exp,Quaternion.im_exp] at hi
  change rate x • x.im = rate y • y.im at hi
  rw [← eq] at hi
  have heq : x.im = y.im := smul_right_injective H hn hi
  have hr : x.re = y.re := by rw [← log_norm x,← log_norm y,e]
  calc
    x = (x.re : H) + x.im := (Quaternion.re_add_im x).symm
    _ = (y.re : H) + y.im := by rw [heq,hr]
    _ = y := Quaternion.re_add_im _

/-- A direct test against the original winding construction. -/
def wound (y a b c r : ℝ) (m n : ℤ) : H × H :=
  let z := point y a b c
  (rewind ((r+m*(2*Real.pi))/r) z.1, rewind ((r+n*(2*Real.pi))/r) z.2)

theorem original (y a b c r : ℝ) (hy : y ≠ 0) (hr : 0 < r)
    (he : b^2+c^2 = r^2-a^2) (m n : ℕ) :
    let v := lifted (param y) (wound y a b c r m n)
    (v.1.fst,v.2.fst) = step (param y) (point y a b c) := by
  dsimp only
  rw [ordinary]
  simpa only [wound, Int.cast_natCast] using rewind_lands y a b c r hy hr he m n

theorem winding_pair (y a b c r : ℝ) (hy : y ≠ 0) (hr : 0 < r)
    (he : b^2+c^2 = r^2-a^2) (m n : ℤ) :
    let u : H := ⟨0,a/r,b/r,c/r⟩
    let v : H := ⟨0,-a/r,c/r,-b/r⟩
    count r u v (lifted (param y) (wound y a b c r m n)) = ((m:ℝ),(n:ℝ)) := by
  intro u v
  apply independent _ _ a a
  · simp only [u]
    field_simp
    nlinarith
  · simp only [v]
    field_simp
    nlinarith
  · apply Quaternion.ext <;> simp [wound,point,first,rewind,param,sheet,v] <;> field_simp
  · apply Quaternion.ext <;> simp [wound,point,second,rewind,param,sheet,u] <;> field_simp

/-- Read a fixed j mark using the k coordinate of the commutator. -/
def readJ (z : D) : H :=
  let k := (bracket z.fst z.snd).imK / (2*z.fst.imI)
  (Real.log ‖z.fst‖ : H) + k⁻¹ • z.fst.im

theorem fixed_j (x : H) (h : (exp x).imI ≠ 0) :
    readJ (exp (box x axisJ)) = x := by
  have k : (bracket (exp x) axisJ).imK = 2*(exp x).imI := by
    simp [bracket,axisJ]
    ring
  have hn : rate x ≠ 0 := by
    intro hz
    apply h
    have e : (exp x).im = rate x • x.im := Quaternion.im_exp x
    rw [hz,zero_smul] at e
    exact congrArg (fun q : H => q.imI) e
  have proj : (exp (box x axisJ)).fst = exp x := project _
  dsimp only [readJ]
  rw [proj,bracket_tag,Quaternion.imK_smul,k, smul_eq_mul,mul_div_cancel_right₀ _ (by positivity : 2*(exp x).imI ≠ 0),
    log_norm,show (exp x).im = rate x • x.im from Quaternion.im_exp x,
    inv_smul_smul₀ hn,Quaternion.re_add_im]


/-- For a fixed exponent, the response to any incoming tangent is
injective whenever the ordinary output has nonzero imaginary part. -/
theorem keep (x u v : H) (hi : (exp x).im ≠ 0)
    (he : exp (box x u) = exp (box x v)) : u = v := by
  have hn : rate x ≠ 0 := by
    intro hz
    apply hi
    rw [show (exp x).im = rate x • x.im from Quaternion.im_exp x,hz,zero_smul]
  have hc := bracket_tag x v
  rw [← he,bracket_tag] at hc
  have eq := smul_right_injective H hn hc
  have hz : bracket (exp x) (v-u) = 0 := by
    unfold bracket at eq ⊢
    rw [mul_sub,sub_mul,show exp x * v - exp x * u - (v * exp x - u * exp x) =
      (exp x * v - v * exp x) - (exp x * u - u * exp x) by abel,eq,sub_self]
  have hz' : bracket x (v-u) = 0 := by
    rw [← bracket_im,show (exp x).im = rate x • x.im from Quaternion.im_exp x] at hz
    unfold bracket at hz
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub] at hz
    rw [← bracket_im]
    exact (smul_eq_zero.mp hz).resolve_left hn
  let d : D := box 0 (v-u)
  have comm : Commute (box x u) d := by
    apply TrivSqZeroExt.ext
    · change x*0 = 0*x
      simp
    · rw [DualNumber.snd_mul,DualNumber.snd_mul]
      change x*(v-u) + u*0 = 0*u + (v-u)*x
      simpa using sub_eq_zero.mp hz'
  have sum : box x u + d = box x v := by
    apply TrivSqZeroExt.ext
    · exact add_zero x
    · change u+(v-u) = v
      abel
  let +nondep : NormedAlgebra ℚ D := .restrictScalars ℚ ℝ D
  have hd : exp d = 1 := by
    apply (isUnit_exp (box x u)).mul_left_cancel
    rw [← exp_add_of_commute comm,sum,he,mul_one]
  have ed : exp d = 1+d := TrivSqZeroExt.exp_inr (v-u)
  rw [ed] at hd
  have hd' : d = 0 := add_left_cancel (hd.trans (add_zero (1:D)).symm)
  exact (sub_eq_zero.mp (show v-u = 0 from congrArg TrivSqZeroExt.snd hd')).symm

abbrev State := D × D
def shadow (z : State) := (z.1.fst,z.2.fst)
def next (L : H) (z : State) : State :=
  (exp (plain L*z.2),exp (plain (-L)*z.1))
def clear (z : H × H) := z.1.im ≠ 0 ∧ z.2.im ≠ 0

theorem next_shadow (L : H) (z : State) :
    shadow (next L z) = step L (shadow z) := by
  simp only [shadow,next,project]
  rfl

theorem leg (L : H) (hl : L ≠ 0) (z w : D) (hz : z.fst = w.fst)
    (hi : (exp (L*z.fst)).im ≠ 0)
    (he : exp (plain L*z) = exp (plain L*w)) : z = w := by
  have aux (q : D) : plain L*q = box (L*q.fst) (L*q.snd) := by
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul]
      change L*q.snd+0*q.fst = L*q.snd
      simp
  rw [aux,aux,← hz] at he
  exact TrivSqZeroExt.ext hz (mul_left_cancel₀ hl (keep _ _ _ hi he))

theorem back (L : H) (hl : L ≠ 0) (z w : State) (hz : shadow z = shadow w)
    (hi : clear (step L (shadow z))) (he : next L z = next L w) : z = w := by
  exact Prod.ext (leg (-L) (neg_ne_zero.mpr hl) z.1 w.1 (Prod.mk.inj hz).1 hi.2
    (Prod.mk.inj he).2) (leg L hl z.2 w.2 (Prod.mk.inj hz).2 hi.1 (Prod.mk.inj he).1)

/-- Let the original mark propagate. Neither leg receives any new ink. -/
theorem return_injective (L : H) (hl : L ≠ 0) (n : ℕ) (z w : State)
    (hz : shadow z = shadow w)
    (hi : ∀ k : ℕ, k < n → clear ((step L)^[k+1] (shadow z)))
    (he : (next L)^[n] z = (next L)^[n] w) : z = w := by
  induction n generalizing z w with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at he
    apply back L hl z w hz (hi 0 (Nat.succ_pos _))
    apply ih _ _ _ _ he
    · rw [next_shadow,next_shadow,hz]
    · intro k hk
      rw [next_shadow,← Function.iterate_succ_apply]
      exact hi (k+1) (Nat.succ_lt_succ hk)

def record (L : H) (n : ℕ) (z : H × H) := (next L)^[n] (lifted L z)

/-- On any known fixed landing, late recordings determine the initial pair. -/
theorem fixed_history (L : H) (hl : L ≠ 0) (n : ℕ) (p q z : H × H)
    (hp : step L p = z) (hq : step L q = z)
    (hf : step L z = z) (hc : clear z)
    (he : record L n p = record L n q) : p = q := by
  have a : shadow (lifted L p) = z := (ordinary L p).trans hp
  have b : shadow (lifted L q) = z := (ordinary L q).trans hq
  have he' := return_injective L hl n (lifted L p) (lifted L q) (a.trans b.symm)
    (fun k _ => by rw [a,Function.iterate_fixed hf];exact hc) he
  rw [← undo_lifted hl p,← undo_lifted hl q,he']

open Real in
theorem signed_exp (y : ℝ) (x : H) (r : ℝ) (hr : 0 < r) (hs : sin r ≠ 0)
    (h : Quaternion.normSq (param y*x).im = r^2) (n : ℤ) :
    NormedSpace.exp (param y*rewind ((r+n*(2*π))/r) x) = NormedSpace.exp (param y*x) := by
  let t := (r+n*(2*π))/r
  have hn : ‖(param y*x).im‖ = r := by
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg (param y*x).im]
  have hi : (param y*rewind t x).im = t • (param y*x).im := by
    apply Quaternion.ext <;> simp [param,rewind] <;> ring
  have he : (param y*rewind t x).re = (param y*x).re := by simp [param,rewind]
  have hp : r+n*(2*π) ≠ 0 := by
    intro h0
    apply hs
    rw [← sin_add_int_mul_two_pi r n,h0,sin_zero]
  have hk : ‖(param y*rewind t x).im‖ = |r+n*(2*π)| := by
    rw [hi,norm_smul,Real.norm_eq_abs,hn]
    convert congrArg abs (div_mul_cancel₀ (r+n*(2*π)) hr.ne') using 1
    rw [abs_mul,abs_of_pos hr]
  have hc : sin |r+n*(2*π)| / |r+n*(2*π)| * t = sin r / r := by
    have he : sin |r+n*(2*π)| / |r+n*(2*π)| = sin (r+n*(2*π)) / (r+n*(2*π)) := by
      rcases le_total 0 (r+n*(2*π)) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,sin_neg,neg_div_neg_eq]
    rw [he,sin_add_int_mul_two_pi]
    unfold t
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp]
  have hx : cos |r+n*(2*π)| = cos r := by
    rw [cos_abs,cos_add_int_mul_two_pi]
  change NormedSpace.exp (param y*rewind t x) = _
  rw [Quaternion.exp_eq,Quaternion.exp_eq,hk,hn,he,hi,hx,smul_smul,hc]

open Real in
theorem signed_lands (y a b c r : ℝ) (hy : y ≠ 0) (hr : 0 < r) (hs : sin r ≠ 0)
    (he : b^2+c^2 = r^2-a^2) (m n : ℤ) :
    let z := point y a b c
    step (param y) (rewind ((r+m*(2*π))/r) z.1, rewind ((r+n*(2*π))/r) z.2) =
      step (param y) z := by
  intro z
  obtain ⟨hu,hv⟩ := crossed y a b c hy
  have hy' : -param y = param (-y) := by apply Quaternion.ext <;> simp [param]
  rw [hy'] at hv
  unfold step z
  rw [hy']
  apply Prod.ext
  · apply signed_exp y _ r hr hs _ n
    rw [hu]
    simp [Quaternion.normSq_def',first]
    linarith
  · apply signed_exp (-y) _ r hr hs _ m
    rw [hv]
    simp [Quaternion.normSq_def',second]
    linarith

/-- The fixed circle can be wound independently; the readout remains
injective for every finite delay, including 639 further updates. -/
theorem ring_history (y a b c r : ℝ) (hy : y ≠ 0) (hr : 0 < r) (hs : Real.sin r ≠ 0)
    (he : b^2+c^2 = r^2-a^2) (hf : step (param y) (point y a b c) = point y a b c)
    (hc : clear (point y a b c)) (delay : ℕ) :
    Function.Injective (fun t : ℤ × ℤ =>
      record (param y) delay (wound y a b c r t.1 t.2)) := by
  have hl : param y ≠ 0 := fun h => hy (congrArg (fun q : H => q.imI) h)
  have land (t : ℤ × ℤ) : step (param y) (wound y a b c r t.1 t.2) = point y a b c := by
    exact (signed_lands y a b c r hy hr hs he t.1 t.2).trans hf
  intro t u h
  have hw := fixed_history _ hl delay _ _ _ (land t) (land u) hf hc h
  have ht := winding_pair y a b c r hy hr he t.1 t.2
  have hu := winding_pair y a b c r hy hr he u.1 u.2
  dsimp only at ht hu
  rw [hw,hu] at ht
  apply Prod.ext
  · exact_mod_cast (Prod.mk.inj ht).1.symm
  · exact_mod_cast (Prod.mk.inj ht).2.symm

/-- Rotating an exponent infinitesimally becomes invisible at a real landing. -/
theorem lost (x t : H) (h : (exp x).im = 0) :
    exp (box x (bracket t x)) = exp (box x 0) := by
  let +nondep : NormedAlgebra ℚ D := .restrictScalars ℚ ℝ D
  have hs : SemiconjBy (box 1 t) (box x 0) (box x (bracket t x)) := by
    apply TrivSqZeroExt.ext
    · change 1*x = x*1
      simp
    · rw [DualNumber.snd_mul,DualNumber.snd_mul]
      change 1*0+t*x = x*t+bracket t x*1
      simp [bracket]
  have he : bracket (exp x) t = 0 := by rw [← bracket_im,h];simp [bracket]
  have e := hs.exp_right.eq
  rw [dual_exp x 0 (by simp),mul_zero] at e
  have q := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul,DualNumber.snd_mul,project] at q
  change 1*0+t*exp x = exp x*t+(exp (box x (bracket t x))).snd*1 at q
  rw [one_mul,zero_add,mul_one,← sub_eq_zero.mp he] at q
  rw [dual_exp x 0 (by simp),mul_zero]
  apply TrivSqZeroExt.ext
  · exact project _
  · exact (add_left_cancel ((add_zero (exp x*t)).trans q)).symm

theorem sharp (x : H) :
    Function.Injective (fun u : H => exp (box x u)) ↔ (exp x).im ≠ 0 ∨ x.im = 0 := by
  constructor
  · intro ha
    by_cases h : (exp x).im = 0
    · right
      have f (t : H) : bracket t x = 0 := ha (lost x t h)
      have p := f (param 1)
      have q := f axisJ
      have i := congrArg (fun z : H => z.imK) q
      have j := congrArg (fun z : H => z.imK) p
      have k := congrArg (fun z : H => z.imJ) p
      simp [axisJ,param,bracket] at i j k
      apply Quaternion.ext <;> simp <;> linarith
    · exact Or.inl h
  · rintro (h|h) u v he
    · exact keep x u v h he
    · have hc (t : H) : t*x = x*t := by
        have e : bracket x t = 0 := by rw [← bracket_im,h];simp [bracket]
        exact (sub_eq_zero.mp e).symm
      change exp (box x u) = exp (box x v) at he
      rw [dual_exp x u (hc u),dual_exp x v (hc v)] at he
      let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
      exact (isUnit_exp x).mul_left_cancel (congrArg TrivSqZeroExt.snd he)

theorem fold_history {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    let y := SuperZeta.Dottie.height d
    ∃ r ∈ Set.Ioo (Real.pi/4) (Real.pi/2), 0 < r^2-rise r^2 ∧
      ∀ b c : ℝ, b^2+c^2 = r^2-rise r^2 →
        ∀ delay : ℕ, Function.Injective (fun t : ℤ × ℤ =>
          record (param y) delay (wound y (rise r) b c r t.1 t.2)) := by
  intro y
  obtain ⟨r,hr,_,hpos,h⟩ := at_fold hd he
  have hy : 0 < y := by
    unfold y
    rw [(SuperZeta.Dottie.dottie_fixed_multiplier hd he).2.2]
    positivity
  have hr' : 0 < r := by linarith [hr.1,Real.pi_pos]
  refine ⟨r,hr,hpos,?_⟩
  intro b c hbc delay
  obtain ⟨hf,ho,_⟩ := h b c hbc
  have hs := Real.sin_pos_of_pos_of_lt_pi hr' (by linarith [hr.2,Real.pi_pos])
  apply ring_history _ _ _ _ _ hy.ne' hr' hs.ne' hbc hf _ delay
  constructor
  · intro hz
    exact ho ⟨congrArg (fun q : H => q.imJ) hz,congrArg (fun q : H => q.imK) hz⟩
  · intro hz
    have hj := congrArg (fun q : H => q.imJ) hz
    have hk := congrArg (fun q : H => q.imK) hz
    simp [point,second,hy.ne'] at hj hk
    subst b
    subst c
    linarith

/-- Each final slot lies outside the complex slice of A. -/
def outside (A : H) (z : H × H) := ¬Commute A z.1 ∧ ¬Commute A z.2

theorem nonreal (A x : H) (h : ¬Commute A x) : x.im ≠ 0 := by
  intro hx
  apply h
  have hb : bracket x A = 0 := by rw [← bracket_im,hx];simp [bracket]
  exact (sub_eq_zero.mp hb).symm

theorem prior {A L : H} (hc : Commute A L) (z : H × H)
    (h : outside A (step L z)) : outside A z :=
  ⟨fun e => h.2 (hc.neg_right.mul_right e).exp_right,
   fun e => h.1 (hc.mul_right e).exp_right⟩

/-- Only a final slice test is needed along a moving paired orbit. -/
theorem terminal {L : H} (hl : L ≠ 0) (n : ℕ) (p q : H × H)
    (same : step L p = step L q)
    (last : outside L (shadow (record L n p)))
    (equal : record L n p = record L n q) : p = q := by
  have walk (v : State) (k : ℕ) : shadow ((next L)^[k] v) = (step L)^[k] (shadow v) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',next_shadow,ih,Function.iterate_succ_apply']
  unfold record at last
  rw [walk] at last
  have all (k : ℕ) (hk : k ≤ n) : outside L ((step L)^[k] (shadow (lifted L p))) := by
    induction hk using Nat.decreasingInduction with
    | self => exact last
    | of_succ k _ ih =>
      rw [Function.iterate_succ_apply'] at ih
      exact prior (Commute.refl L) _ ih
  have eq : shadow (lifted L p) = shadow (lifted L q) :=
    (ordinary L p).trans (same.trans (ordinary L q).symm)
  have ge := return_injective L hl n _ _ eq (fun k hk =>
    ⟨nonreal L _ (all (k+1) hk).1,nonreal L _ (all (k+1) hk).2⟩) equal
  rw [← undo_lifted hl p,← undo_lifted hl q,ge]

/-- Ordered word of left multipliers. The head acts first. -/
def follow : List H → D → D
  | [], x => x
  | L::ls, x => follow ls (exp (plain L*x))

theorem word {A : H} (ls : List H) (hc : ∀ L ∈ ls, L ≠ 0 ∧ Commute A L)
    (p q : D) (same : p.fst = q.fst) (last : ¬Commute A (follow ls p).fst)
    (eq : follow ls p = follow ls q) : p = q := by
  induction ls generalizing p q with
  | nil => exact eq
  | cons L ls ih =>
    obtain ⟨hl,hc'⟩ := hc L (by simp)
    have hh : ∀ M ∈ ls, M ≠ 0 ∧ Commute A M := fun M hm => hc M (by simp [hm])
    have f (v : D) : (exp (plain L*v)).fst = exp (L*v.fst) := project _
    have prev (w : List H) (hw : ∀ M ∈ w, M ≠ 0 ∧ Commute A M) (v : D)
        (h : Commute A v.fst) : Commute A (follow w v).fst := by
      induction w generalizing v with
      | nil => exact h
      | cons M w hw' =>
        apply hw' (fun X hX => hw X (by simp [hX]))
        rw [project]
        exact ((hw M (by simp)).2.mul_right h).exp_right
    have hi : ¬Commute A (exp (L*p.fst)) := by
      rw [← f]
      exact fun h => last (prev ls hh _ h)
    exact leg L hl p q same (nonreal A _ hi) (ih hh _ _ (by rw [f,f,same]) last eq)

/-- One initial painted exponential followed by an arbitrary common
word. Its signs may vary. No assumption on intermediate angles. -/
theorem word_history (A : H) (ls : List H) (hc : ∀ L ∈ ls, L ≠ 0 ∧ Commute A L)
    (x y : H) (same : exp x = exp y)
    (last : ¬Commute A (follow ls (exp (paint x))).fst)
    (equal : follow ls (exp (paint x)) = follow ls (exp (paint y))) : x = y := by
  have hs : (exp (paint x)).fst = (exp (paint y)).fst :=
    (project (paint x)).trans (same.trans (project (paint y)).symm)
  have e := word ls hc _ _ hs last equal
  rw [← recover x,← recover y,e]

end FieldTarget.Spire.Wind
end
#print axioms FieldTarget.Spire.Wind.recover
#print axioms FieldTarget.Spire.Wind.ordinary
#print axioms FieldTarget.Spire.Wind.undo_lifted
#print axioms FieldTarget.Spire.Wind.fixed_scalar
#print axioms FieldTarget.Spire.Wind.fixed_j
#print axioms FieldTarget.Spire.Wind.sharp
#print axioms FieldTarget.Spire.Wind.winding_pair
#print axioms FieldTarget.Spire.Wind.signed_lands
#print axioms FieldTarget.Spire.Wind.fold_history
#print axioms FieldTarget.Spire.Wind.terminal
#print axioms FieldTarget.Spire.Wind.word_history
