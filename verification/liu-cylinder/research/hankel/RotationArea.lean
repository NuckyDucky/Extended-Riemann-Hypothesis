import PaintOrders
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Finite rotations of plane polygons. Coordinates j,k describe the path.
The i component is normal to the plane. Each area in this file is twice
the corresponding area of a triangle with a vertex at the origin.
-/
noncomputable section
open NormedSpace Set
namespace FieldTarget.Spire.Orders.RotationArea
abbrev Pt := ℝ × ℝ

def vec (p : Pt) : H := ⟨0,0,p.1,p.2⟩
def axis : H := ⟨0,1,0,0⟩
def det (a b : Pt) : ℝ := a.1*b.2-a.2*b.1
def edge (a b : Pt) := vec b - vec a
def spin (d : H) (t : ℝ) := exp (t • d)
def axisCoord : H →L[ℝ] ℝ := ⟨QuaternionAlgebra.imIₗ _ _ _, Quaternion.continuous_imI⟩

theorem axis_deriv {F : ℝ → H} {d : H} {x : ℝ} (h : HasDerivAt F d x) :
    HasDerivAt (fun y => (F y).imI) d.imI x :=
  axisCoord.hasFDerivAt.comp_hasDerivAt x h

@[simp] theorem spin_zero (d : H) : spin d 0 = 1 := by simp [spin]
@[simp] theorem edge_re (a b : Pt) : (edge a b).re = 0 := by simp [edge,vec]
@[simp] theorem vec_zero : vec 0 = 0 := by apply Quaternion.ext <;> simp [vec]

theorem unit {d : H} (hd : d.re = 0) (t : ℝ) : ‖spin d t‖ = 1 := by
  rw [spin,Quaternion.norm_exp]
  simp [hd]

theorem normal_sq (q : H) :
    ‖q‖^2 = q.re^2+q.imI^2+q.imJ^2+q.imK^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']

@[simp] theorem unit_axis : ‖axis‖ = 1 := by
  have h := normal_sq axis
  change ‖axis‖^2 = (0:ℝ)^2 + 1^2 + 0^2 + 0^2 at h
  nlinarith [norm_nonneg axis]

theorem normal_error {q : H} (h : ‖q‖ = 1) :
    |q.imI-1| = ‖q-axis‖^2/2 := by
  have h₁ := normal_sq q
  rw [h] at h₁
  have h₂ : q.imI ≤ 1 := by
    nlinarith [sq_nonneg q.re,sq_nonneg q.imJ,sq_nonneg q.imK]
  rw [abs_of_nonpos (sub_nonpos.mpr h₂),normal_sq]
  simp [axis]
  linarith

theorem im_le (q : H) : |q.imI| ≤ ‖q‖ := by
  nlinarith [normal_sq q,norm_nonneg q,sq_abs q.imI,
    sq_nonneg q.re,sq_nonneg q.imJ,sq_nonneg q.imK]

theorem bracket (a b : Pt) :
    vec b * edge a b - edge a b * vec b = (2*det a b) • axis := by
  apply Quaternion.ext <;> simp [vec,edge,axis,det] <;> ring

theorem unit_dist {x y : H} (hx : ‖x‖ = 1) :
    ‖x*y-1‖ ≤ ‖x-1‖ + ‖y-1‖ := by
  have h : x*y-1 = x-1+x*(y-1) := by noncomm_ring
  rw [h]
  exact (norm_add_le ..).trans (by rw [norm_mul,hx,one_mul])

theorem sandwich {x y : H} (hy : ‖y‖ = 1) :
    ‖x*axis*y-axis‖ ≤ ‖x-1‖+‖y-1‖ := by
  have h : x*axis*y-axis = (x-1)*axis*y+axis*(y-1) := by noncomm_ring
  rw [h]
  exact (norm_add_le ..).trans (by simp [norm_mul,hy])

theorem spin_dist {d : H} (hd : d.re = 0) (t : ℝ) :
    ‖spin d t - 1‖ ≤ |t| * ‖d‖ := by
  let f := fun s : ℝ => spin d (s*t)
  let g := fun s : ℝ => t • (d * spin d (s*t))
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have h : HasDerivAt (fun y : ℝ => y*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
    exact (hasDerivAt_exp_smul_const' d (s*t)).scomp s h
  have hg (s : ℝ) : ‖g s‖ ≤ |t| * ‖d‖ := by
    simp [g,norm_smul,norm_mul,unit hd]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => hg x)
  simpa [f] using h

/-- Moving a single vertex across its edge rotation. -/
def slide (a b : Pt) (t : ℝ) (x y : H) (s : ℝ) :=
  x * spin (edge a b) ((1-s)*t) * vec b * spin (edge a b) (s*t) * y

def middle (a b : Pt) (t : ℝ) (x y : H) (s : ℝ) :=
  (x * spin (edge a b) ((1-s)*t)) * axis * (spin (edge a b) (s*t) * y)

def defect (a b : Pt) (t : ℝ) :=
  vec b * spin (edge a b) t - spin (edge a b) t * vec b

theorem endpoints (a b : Pt) (t : ℝ) (x y : H) :
    slide a b t x y 1 - slide a b t x y 0 = x * defect a b t * y := by
  simp [slide,defect]
  noncomm_ring

theorem comp_right {f : ℝ → ℝ} {s u : ℝ} (d : H) (hf : HasDerivAt f u s) :
    HasDerivAt (fun x => spin d (f x)) (u • (spin d (f s) * d)) s :=
  (hasDerivAt_exp_smul_const d (f s)).scomp s hf

theorem comp_left {f : ℝ → ℝ} {s u : ℝ} (d : H) (hf : HasDerivAt f u s) :
    HasDerivAt (fun x => spin d (f x)) (u • (d * spin d (f s))) s :=
  (hasDerivAt_exp_smul_const' d (f s)).scomp s hf

theorem product_rule (x y p d A B : H) (t : ℝ) :
    t • ((x*A)*(p*d-d*p)*(B*y)) =
      (x * ((-t) • (A*d)) * p * B + x*A*p * (t • (d*B))) * y := by
  simp only [mul_smul_comm,smul_mul_assoc]
  rw [neg_smul, ← smul_neg, ← smul_add, smul_mul_assoc]
  congr 1
  noncomm_ring

theorem derivative (a b : Pt) (t : ℝ) (x y : H) (s : ℝ) :
    HasDerivAt (slide a b t x y) ((2*t*det a b) • middle a b t x y s) s := by
  let d := edge a b
  have hl : HasDerivAt (fun z : ℝ => (1-z)*t) (-t) s := by
    simpa using ((hasDerivAt_id' s).const_sub 1).mul_const t
  have hr : HasDerivAt (fun z : ℝ => z*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
  have h₁ : HasDerivAt (fun z => spin d ((1-z)*t))
      ((-t) • (spin d ((1-s)*t) * d)) s :=
    comp_right d hl
  have h₂ : HasDerivAt (fun z => spin d (z*t)) (t • (d * spin d (s*t))) s :=
    comp_left d hr
  have h := ((((h₁.const_mul x).mul_const (vec b)).mul h₂).mul_const y)
  have key : (2*t*det a b) • middle a b t x y s =
      t • ((x*spin d ((1-s)*t)) * (vec b * d - d * vec b) * (spin d (s*t)*y)) := by
    unfold middle
    dsimp only [d]
    rw [bracket,mul_smul_comm,smul_mul_assoc,smul_smul]
    congr 1
    ring
  rw [key, product_rule]
  exact h

theorem defect_bound (a b : Pt) (t : ℝ) :
    ‖defect a b t‖ ≤ 2 * |t| * |det a b| := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := 2 * |t| * |det a b|) (fun x _ => (derivative a b t 1 1 x).hasDerivWithinAt)
    (fun x _ => by simp [middle,norm_smul,norm_mul,unit (edge_re a b)])
  rw [endpoints,one_mul,mul_one] at h
  exact h

theorem middle_dist (a b : Pt) (t : ℝ) {x y : H} {L R : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (dx : ‖x-1‖ ≤ |t| * L) (dy : ‖y-1‖ ≤ |t| * R) (s : ℝ) (hs : s ∈ Ico 0 1) :
    ‖middle a b t x y s - axis‖ ≤ |t| * (L + ‖edge a b‖ + R) := by
  have hd := edge_re a b
  have h₁ := (unit_dist (y := spin (edge a b) ((1-s)*t)) hx).trans
    (add_le_add dx (spin_dist hd _))
  have h₂ := (unit_dist (y := y) (unit hd (s*t))).trans (add_le_add (spin_dist hd _) dy)
  have hu : ‖spin (edge a b) (s*t) * y‖ = 1 := by rw [norm_mul,unit hd,hy,mul_one]
  refine ((sandwich hu).trans (add_le_add h₁ h₂)).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le),abs_mul,abs_of_nonneg hs.1]
  exact le_of_eq (by ring)

theorem slide_error (a b : Pt) (t : ℝ) {x y : H} {L R : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (dx : ‖x-1‖ ≤ |t| * L) (dy : ‖y-1‖ ≤ |t| * R) :
    |(x * defect a b t * y).imI - 2*t*det a b| ≤
      |t|^3 * (L + ‖edge a b‖ + R)^2 * |det a b| := by
  let C := 2*t*det a b
  let f := fun s : ℝ => (slide a b t x y s).imI - s*C
  let g := fun s : ℝ => C*((middle a b t x y s).imI-1)
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have h := (axis_deriv (derivative a b t x y s)).sub ((hasDerivAt_id' s).mul_const C)
    have e : g s = ((2*t*det a b) • middle a b t x y s).imI - 1*C := by
      change C*((middle a b t x y s).imI-1) = C * (middle a b t x y s).imI - 1*C
      ring
    rw [e]
    exact h
  have hg (s : ℝ) (hs : s ∈ Ico 0 1) : ‖g s‖ ≤ |t|^3 * (L + ‖edge a b‖ + R)^2 * |det a b| := by
    have hu : ‖middle a b t x y s‖ = 1 := by
      simp [middle,norm_mul,hx,hy,unit (edge_re a b)]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (middle_dist a b t hx hy dx dy s hs) 2
    rw [show g s = C*((middle a b t x y s).imI-1) from rfl, Real.norm_eq_abs,abs_mul,
      normal_error hu]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg C)).trans ?_
    simp only [C,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  have bound := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hf s).hasDerivWithinAt) hg
  rw [← endpoints]
  change |(slide a b t x y 1).imI - (slide a b t x y 0).imI - C| ≤ _
  have e : (slide a b t x y 1).imI - (slide a b t x y 0).imI - C = f 1 - f 0 := by
    unfold f
    ring
  rw [e,← Real.norm_eq_abs]
  exact bound

/-- Starting at a, follow the remaining vertices and close back to zero. -/
def turn (a : Pt) : List Pt → ℝ → H
  | [] => spin (edge a 0)
  | b::l => spin (edge a b) * turn b l

def length (a : Pt) : List Pt → ℝ
  | [] => ‖edge a 0‖
  | b::l => ‖edge a b‖ + length b l

def area (a : Pt) : List Pt → ℝ
  | [] => 0
  | b::l => det a b + area b l

def cost (a : Pt) : List Pt → ℝ
  | [] => 0
  | b::l => |det a b| + cost b l

@[simp] theorem turn_unit (a : Pt) (l : List Pt) (t : ℝ) : ‖turn a l t‖ = 1 := by
  induction l generalizing a with
  | nil => exact unit (edge_re a 0) t
  | cons b l ih => rw [turn,Pi.mul_apply,norm_mul,unit (edge_re a b),ih,mul_one]

@[simp] theorem turn_zero (a : Pt) (l : List Pt) : turn a l 0 = 1 := by
  induction l generalizing a with
  | nil => exact spin_zero _
  | cons b l ih => rw [turn, Pi.mul_apply,spin_zero,ih,one_mul]

theorem turn_dist (a : Pt) (l : List Pt) (t : ℝ) :
    ‖turn a l t - 1‖ ≤ |t| * length a l := by
  induction l generalizing a with
  | nil => exact spin_dist (edge_re a 0) t
  | cons b l ih =>
    rw [turn,Pi.mul_apply,length,mul_add]
    exact (unit_dist (unit (edge_re a b) t)).trans (add_le_add (spin_dist (edge_re a b) t) (ih b))

/-- The part of the derivative left after subtracting the initial point. -/
def err (a : Pt) : List Pt → ℝ → H
  | [], _ => 0
  | b::l,t => defect a b t * turn b l t + spin (edge a b) t * err b l t

theorem telescope (a : Pt) (l : List Pt) (t : ℝ) :
    HasDerivAt (turn a l) (err a l t - vec a * turn a l t) t := by
  induction l generalizing a with
  | nil =>
    have he : edge a 0 = -vec a := by simp [edge]
    rw [turn,err,he,zero_sub,← neg_mul]
    exact hasDerivAt_exp_smul_const' (-vec a) t
  | cons b l ih =>
    have hd : HasDerivAt (spin (edge a b)) (edge a b * spin (edge a b) t) t :=
      hasDerivAt_exp_smul_const' _ _
    rw [turn,err,Pi.mul_apply]
    convert hd.mul (ih b) using 1
    simp only [defect,edge]
    noncomm_ring

theorem err_norm (a : Pt) (l : List Pt) (t : ℝ) :
    ‖err a l t‖ ≤ 2 * |t| * cost a l := by
  induction l generalizing a with
  | nil => simp [err,cost]
  | cons b l ih =>
    rw [err,cost,mul_add]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,unit (edge_re a b),turn_unit,one_mul,mul_one]
    exact add_le_add (defect_bound a b t) (ih b)

theorem err_normal (a : Pt) (l : List Pt) (t : ℝ) {x : H} {L : ℝ}
    (hx : ‖x‖ = 1) (dx : ‖x-1‖ ≤ |t| * L) :
    |(x * err a l t).imI - 2*t*area a l| ≤ |t|^3 * (L+length a l)^2 * cost a l := by
  induction l generalizing a x L with
  | nil => simp [err,cost,area]
  | cons b l ih =>
    have hu := unit (edge_re a b) t
    have h₁ := slide_error a b t hx (turn_unit b l t) dx (turn_dist b l t)
    have h₂ := ih b (x := x*spin (edge a b) t) (L := L + ‖edge a b‖)
      (by rw [norm_mul,hx,hu,mul_one])
      (by rw [mul_add]; exact (unit_dist hx).trans (add_le_add dx (spin_dist (edge_re a b) t)))
    rw [err,area,cost,length,← add_assoc L,mul_add,mul_add,mul_add,← mul_assoc,← mul_assoc x,
        QuaternionAlgebra.imI_add,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)

/-- Integration on [0,1] after scaling by t, including negative t. -/
theorem integrate_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (n : ℕ) (B : ℝ)
    (df : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, ‖g t‖ ≤ ((n:ℝ)+1) * |t|^n * B) (t : ℝ) :
    ‖f t - f 0‖ ≤ |t|^(n+1) * B := by
  let F := fun s : ℝ => f (s*t) - f 0
  let G := fun s : ℝ => t • g (s*t)
  let b := fun s : ℝ => s^(n+1) * (|t|^(n+1)*B)
  let db := fun s : ℝ => ((n:ℝ)+1)*s^n * (|t|^(n+1)*B)
  have dF (s : ℝ) : HasDerivAt F (G s) s := by
    have hs : HasDerivAt (fun z : ℝ => z*t) t s := by simpa using (hasDerivAt_id' s).mul_const t
    have aux {k : ℝ → ℝ} (h : HasDerivAt k t s) :
        HasDerivAt (fun z => f (k z)) (t • g (k s)) s := (df (k s)).scomp s h
    exact (aux hs).sub_const (f 0)
  have dB (s : ℝ) : HasDerivAt b (db s) s := by
    simpa [b,db] using ((hasDerivAt_id' s).pow (n+1)).mul_const (|t|^(n+1)*B)
  have bound (s : ℝ) (hs : s ∈ Ico 0 1) : ‖G s‖ ≤ db s := by
    rw [show G s = t • g (s*t) from rfl,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb (s*t)) (abs_nonneg t)).trans ?_
    rw [abs_mul,abs_of_nonneg hs.1,mul_pow]
    unfold db
    exact le_of_eq (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := F) (a := 0) (b := 1) (f' := G) (B := b) (B' := db)
    (fun s _ => (dF s).continuousAt.continuousWithinAt)
    (fun s _ => (dF s).hasDerivWithinAt) (by simp [F,b]) dB bound
    (x := 1) (by simp)
  simpa [F,b] using h

theorem full_deriv (l : List Pt) (t : ℝ) : HasDerivAt (turn 0 l) (err 0 l t) t := by
  simpa only [vec_zero,zero_mul,sub_zero] using telescope 0 l t

/-- At every strength, the whole product is controlled by the absolute
double areas. There is no perimeter factor in this upper bound. -/
theorem rotation_bound (l : List Pt) (t : ℝ) :
    ‖turn 0 l t - 1‖ ≤ t^2 * cost 0 l := by
  have h := integrate_power 1 (cost 0 l) (full_deriv l)
    (fun x => by norm_num; exact err_norm 0 l x) t
  simpa using h

theorem area_deriv (l : List Pt) (t : ℝ) :
    HasDerivAt (fun u => (turn 0 l u).imI - u^2 * area 0 l)
      ((err 0 l t).imI - 2*t*area 0 l) t := by
  have h : HasDerivAt (fun u : ℝ => u^2 * area 0 l) (2*t*area 0 l) t := by
    simpa using ((hasDerivAt_id' t).pow 2).mul_const (area 0 l)
  exact (axis_deriv (full_deriv l t)).sub h

/-- Error for a non-infinitesimal reading of the signed double area. -/
theorem signed_error (l : List Pt) (t : ℝ) :
    |(turn 0 l t).imI - t^2 * area 0 l| ≤ t^4 * (length 0 l)^2 * cost 0 l / 4 := by
  have h := integrate_power (g := fun u => (err 0 l u).imI-2*u*area 0 l) 3
    ((length 0 l)^2 * cost 0 l / 4) (area_deriv l) (fun u => by
      have en := err_normal 0 l u (x := 1) (L := 0) norm_one (by simp)
      rw [one_mul,zero_add] at en
      rw [Real.norm_eq_abs]
      refine en.trans ?_
      push_cast
      exact le_of_eq (by ring)) t
  simp only [turn_zero,QuaternionAlgebra.imI_one,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_mul,sub_zero,Real.norm_eq_abs] at h
  have pow : |t|^(3+1) = t^4 := by rw [show (3:ℕ)+1 = 2*2 by rfl,pow_mul,sq_abs]; ring
  rw [pow] at h
  exact h.trans_eq (by ring)

theorem one_sign (l : List Pt) (ha : area 0 l = cost 0 l) (t : ℝ) (ht : t ≠ 0) :
    0 ≤ area 0 l - ‖turn 0 l t - 1‖ / t^2 ∧
    area 0 l - ‖turn 0 l t - 1‖ / t^2 ≤ (t * length 0 l)^2 / 4 * area 0 l := by
  have hp := sq_pos_of_ne_zero ht
  constructor
  · rw [ha]
    exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact rotation_bound l t))
  · have h := (abs_le.mp (signed_error l t)).1
    rw [← ha] at h
    have hj : (turn 0 l t).imI ≤ ‖turn 0 l t - 1‖ := by
      simpa using (le_abs_self _).trans (im_le (turn 0 l t - 1))
    rw [sub_le_comm, le_div_iff₀ hp]
    linarith


/-- Reverse any individual triangle whose measured normal points down.
Only the measured quaternion is needed for this decision. -/
def upward (v : H) : H := if 0 ≤ v.imI then v else star v

theorem up_norm (v : H) : ‖upward v‖ = ‖v‖ := by
  unfold upward
  split <;> simp

theorem up_dist (v : H) : ‖upward v - 1‖ = ‖v - 1‖ := by
  unfold upward
  split
  · rfl
  · simpa using Quaternion.norm_star (v-1)

theorem up_im (v : H) : (upward v).imI = |v.imI| := by
  unfold upward
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · rename_i h
    simpa using (abs_of_neg (lt_of_not_ge h)).symm

def tri (a b : Pt) (t : ℝ) := upward (turn 0 [a,b] t)
def collect (a : Pt) : List Pt → ℝ → H
  | [], _ => 1
  | b::l, t => tri a b t * collect b l t

theorem tri_unit (a b : Pt) (t : ℝ) : ‖tri a b t‖ = 1 := by
  rw [tri,up_norm,turn_unit]

theorem tri_dist (a b : Pt) (t : ℝ) : ‖tri a b t-1‖ ≤ t^2 * |det a b| := by
  rw [tri,up_dist]
  have h : cost 0 [a,b] = |det a b| := by simp [cost,det]
  rw [← h]
  exact rotation_bound _ _

theorem tri_error (a b : Pt) (t : ℝ) :
    t^2 * |det a b| - (tri a b t).imI ≤
      t^4 * (length 0 [a,b])^2 * |det a b| / 4 := by
  have he := signed_error [a,b] t
  have ha : area 0 [a,b] = det a b := by simp [area,det]
  have hc : cost 0 [a,b] = |det a b| := by simp [cost,det]
  rw [ha,hc] at he
  rw [tri,up_im,← abs_of_nonneg (sq_nonneg t),← abs_mul]
  rw [abs_sub_comm] at he
  exact (abs_sub_abs_le_abs_sub ..).trans he

theorem collect_dist (a : Pt) (l : List Pt) (t : ℝ) :
    ‖collect a l t - 1‖ ≤ t^2 * cost a l := by
  induction l generalizing a with
  | nil => simp [collect,cost]
  | cons b l ih =>
    rw [collect,cost,mul_add]
    exact (unit_dist (tri_unit a b t)).trans (add_le_add (tri_dist ..) (ih b))

theorem mixed (x y : H) :
    x.imI + y.imI - (x*y).imI ≤ ‖x-1‖ * ‖y-1‖ := by
  have h := (neg_le_abs _).trans (im_le ((x-1)*(y-1)))
  rw [norm_mul,sub_mul,mul_sub,one_mul,mul_one] at h
  simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h

theorem endpoint (a b : Pt) : ‖vec a‖ ≤ ‖edge a b‖ + ‖vec b‖ := by
  have h := norm_sub_le (vec b) (edge a b)
  rw [edge, sub_sub_cancel,add_comm] at h
  exact h

theorem to_origin (a : Pt) (l : List Pt) : ‖vec a‖ ≤ length a l := by
  induction l generalizing a with
  | nil => simp [length,edge]
  | cons b l ih =>
    rw [length]
    exact (endpoint a b).trans (add_le_add le_rfl (ih b))

theorem from_origin (a b : Pt) : ‖vec b‖ ≤ ‖vec a‖ + ‖edge a b‖ := by
  have h := endpoint b a
  rw [edge,norm_sub_rev,add_comm] at h
  exact h

theorem length_drop (a b : Pt) (l : List Pt) :
    ‖vec b‖ + length b l ≤ ‖vec a‖ + length a (b::l) := by
  rw [length,← add_assoc]
  exact add_le_add (from_origin a b) le_rfl

theorem triangle_length (a b : Pt) (l : List Pt) :
    length 0 [a,b] ≤ ‖vec a‖ + length a (b::l) := by
  have h : length 0 [a,b] = ‖vec a‖ + (‖edge a b‖ + ‖vec b‖) := by simp [length,edge]
  rw [h,length]
  exact add_le_add le_rfl (add_le_add le_rfl (to_origin b l))

theorem cost_nonneg (a : Pt) (l : List Pt) : 0 ≤ cost a l := by
  induction l generalizing a with
  | nil => simp [cost]
  | cons b l ih => exact add_nonneg (abs_nonneg _) (ih b)

theorem collect_error (a : Pt) (l : List Pt) (L t : ℝ)
    (hL : ‖vec a‖ + length a l ≤ L) :
    t^2 * cost a l - (collect a l t).imI ≤
      t^4 * (L^2 * cost a l / 4 + (cost a l)^2 / 2) := by
  induction l generalizing a with
  | nil => simp [cost,collect]
  | cons b l ih =>
    have h₁ := tri_error a b t
    have h₂ := ih b ((length_drop a b l).trans hL)
    have h₃ := (mixed (tri a b t) (collect b l t)).trans
      (mul_le_mul (tri_dist ..) (collect_dist ..) (norm_nonneg _) (by positivity))
    have h₄ : 0 ≤ length 0 [a,b] := (norm_nonneg _).trans (to_origin ..)
    have h₅ := pow_le_pow_left₀ h₄ ((triangle_length a b l).trans hL) 2
    have h₆ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ t^4)) (abs_nonneg (det a b))
    have h₇ : 0 ≤ t^4 * |det a b|^2 := by positivity
    rw [cost,collect]
    linarith only [h₁,h₂,h₃,h₆,h₇]

theorem det_bound (a b : Pt) : |det a b| ≤ ‖vec a‖ * ‖edge a b‖ := by
  have e : vec a * edge a b - edge a b * vec a = (2 * det a b) • axis := by
    apply Quaternion.ext <;> simp [vec,edge,axis,det] <;> ring
  have h := norm_sub_le (vec a * edge a b) (edge a b * vec a)
  rw [e,norm_smul,unit_axis,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    norm_mul,norm_mul] at h
  linarith

theorem cost_bound (a : Pt) (l : List Pt) :
    cost a l ≤ ‖vec a‖ * length a l + (length a l)^2/2 := by
  induction l generalizing a with
  | nil => rw [cost,length]; positivity
  | cons b l ih =>
    have h := mul_le_mul_of_nonneg_right (from_origin a b)
      ((norm_nonneg _).trans (to_origin b l))
    rw [cost,length]
    linarith only [ih b,det_bound a b,h,sq_nonneg ‖edge a b‖]

/-- One product for both orientations, with the same scale t on each triangle. -/
theorem both_signs (l : List Pt) (t : ℝ) (ht : t ≠ 0) :
    0 ≤ cost 0 l - ‖collect 0 l t - 1‖/t^2 ∧
    cost 0 l - ‖collect 0 l t - 1‖/t^2 ≤ (t * length 0 l)^2 / 2 * cost 0 l := by
  have hp := sq_pos_of_ne_zero ht
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [mul_comm]; exact collect_dist 0 l t))
  · have h := collect_error 0 l (length 0 l) t (by simp)
    have hc : cost 0 l ≤ (length 0 l)^2/2 := by simpa using cost_bound 0 l
    have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity : 0 ≤ t^4) (cost_nonneg 0 l))
    have hi : (collect 0 l t).imI ≤ ‖collect 0 l t - 1‖ := by
      simpa using (le_abs_self _).trans (im_le (collect 0 l t-1))
    rw [sub_le_comm, le_div_iff₀ hp]
    linarith only [h,hm,hi]

theorem capture (l : List Pt) (t : ℝ) (ht : t ≠ 0) (h : |t * length 0 l| ≤ 1/2) :
    7/8 * cost 0 l ≤ ‖collect 0 l t - 1‖ / t^2 ∧
    ‖collect 0 l t - 1‖ / t^2 ≤ cost 0 l := by
  have hs : (t * length 0 l)^2 ≤ 1/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    linarith
  have hm := mul_le_mul_of_nonneg_right hs (cost_nonneg 0 l)
  obtain ⟨h₁,h₂⟩ := both_signs l t ht
  constructor <;> linarith

#print axioms tri_error
#print axioms collect_dist
#print axioms collect_error
#print axioms cost_bound
#print axioms both_signs
#print axioms capture

#print axioms normal_error
#print axioms bracket
#print axioms derivative
#print axioms defect_bound
#print axioms slide_error
#print axioms telescope
#print axioms err_norm
#print axioms err_normal
#print axioms integrate_power
#print axioms rotation_bound
#print axioms signed_error
#print axioms one_sign
end FieldTarget.Spire.Orders.RotationArea
