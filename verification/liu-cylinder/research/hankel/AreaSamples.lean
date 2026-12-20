import RotationArea
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Central

/-!
Recover signed double area from finitely many rotation strengths.
The first difference acts on the strength index. A product estimate for
these differences avoids assuming any higher derivatives of a quotient at zero.
-/
noncomputable section
set_option autoImplicit false
open NormedSpace Set Function
namespace FieldTarget.Spire.Orders.RotationArea.Samples

abbrev delta (n : ℕ) (f : ℝ → H) := (fwdDiff (1:ℝ))^[n] f

theorem next (n : ℕ) (f : ℝ → H) (k : ℝ) :
    delta (n+1) f k = delta n f (k+1) - delta n f k := by
  rw [delta, iterate_succ_apply']
  rfl

theorem first (n : ℕ) (f : ℝ → H) (k : ℝ) :
    delta (n+1) f k = delta n (fun i => f (i+1)-f i) k := by
  rw [delta,iterate_succ_apply]
  rfl

theorem add (n : ℕ) (f g : ℝ → H) (k : ℝ) :
    delta n (fun i => f i + g i) k = delta n f k + delta n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [next,next,next,ih,ih]; abel

theorem scale (n : ℕ) (r : ℝ) (f : ℝ → H) (k : ℝ) :
    delta n (fun i => r • f i) k = r • delta n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [next,next,ih,ih,smul_sub]

theorem shift (n : ℕ) (f : ℝ → H) (k : ℝ) :
    delta n (fun i => f (i+1)) k = delta n f (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [next,next,ih,ih]

def Bound (f : ℝ → H) (C r : ℝ) := ∀ n k, ‖delta n f k‖ ≤ C*r^n

theorem inc {f : ℝ → H} {C r : ℝ} (hf : Bound f C r) :
    Bound (fun k => f (k+1)-f k) (C*r) r := by
  intro n k
  rw [← first]
  exact (hf _ _).trans_eq (by ring)

theorem product {f g : ℝ → H} {C D r s : ℝ}
    (hf : Bound f C r) (hg : Bound g D s) :
    Bound (fun i => f i * g i) (C*D) (r+s) := by
  intro n k
  induction n generalizing f g C D with
  | zero =>
    change ‖f k * g k‖ ≤ _
    rw [norm_mul]
    simpa only [pow_zero,mul_one,delta,iterate_zero_apply] using
      mul_le_mul (hf 0 k) (hg 0 k) (norm_nonneg _) ((norm_nonneg _).trans (hf 0 k))
  | succ n ih =>
    have hgs : Bound (fun i => g (i+1)) D s := by
      intro j l
      rw [shift]
      exact hg j _
    have ident : (fun i => f (i+1) * g (i+1) - f i * g i) =
        (fun i => (f (i+1)-f i) * g (i+1) + f i * (g (i+1)-g i)) := by
      funext i
      noncomm_ring
    rw [first,ident,add]
    exact (norm_add_le ..).trans ((add_le_add (ih (inc hf) hgs) (ih hf (inc hg))).trans_eq
      (by ring))

theorem const_bound (v : H) (hv : ‖v‖ = 1) : Bound (fun _ => v) 1 0 := by
  intro n k
  have h (j : ℕ) (a : ℝ) : delta (j+1) (fun _ => v) a = 0 := by
    induction j generalizing a with
    | zero => rw [next]; exact sub_self v
    | succ j ih => rw [next,ih,ih,sub_self]
  cases n with
  | zero => simpa [delta] using hv.le
  | succ j => simp [h]

def ramp (d : H) (t : ℝ) (k : ℝ) := spin d (k*t)

theorem ramp_shift (d : H) (t k : ℝ) : ramp d t (k+1) = ramp d t k * spin d t := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  unfold ramp spin
  rw [add_mul,one_mul,add_smul,exp_add_of_commute]
  exact ((Commute.refl d).smul_left _).smul_right _

theorem ramp_bound {d : H} (hd : d.re = 0) (t : ℝ) :
    Bound (ramp d t) 1 (|t| * ‖d‖) := by
  have eq (n : ℕ) (k : ℝ) :
      delta n (ramp d t) k = ramp d t k * (spin d t - 1)^n := by
    induction n generalizing k with
    | zero => simp [delta]
    | succ n ih =>
      rw [next,ih,ih,ramp_shift,pow_succ']
      noncomm_ring
  intro n k
  rw [eq,norm_mul,norm_pow,ramp,unit hd]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (spin_dist hd _) n)
    (by norm_num)

theorem turn_bound (a : Pt) (l : List Pt) (t : ℝ) :
    Bound (fun k => turn a l (k*t)) 1 (|t| * length a l) := by
  induction l generalizing a with
  | nil => exact ramp_bound (edge_re a 0) _
  | cons b l ih =>
    have h := product
      (ramp_bound (edge_re a b) t) (ih b)
    simpa only [turn,Pi.mul_apply,length,mul_add,one_mul,ramp] using h

theorem zero (n : ℕ) (k : ℝ) : delta n (fun _ => 0) k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [next,ih,ih,sub_self]

theorem sub (n : ℕ) (f g : ℝ → H) (k : ℝ) :
    delta n (fun i => f i - g i) k = delta n f k - delta n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [next,next,next,ih,ih]; abel

theorem differentiated {F G : ℝ → ℝ → H} (n : ℕ) (k u : ℝ)
    (h : ∀ i, HasDerivAt (fun v => F v i) (G u i) u) :
    HasDerivAt (fun v => delta n (F v) k) (delta n (G u) k) u := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih => simp only [next]; exact (ih _).sub (ih _)

theorem middle_bound (a b : Pt) (l : List Pt) (t : ℝ) {x : ℝ → H} {L : ℝ}
    (hx : Bound x 1 (|t| * L)) (s : ℝ) (hs : s ∈ Ico 0 1) :
    Bound (fun k => middle a b (k*t) (x k) (turn b l (k*t)) s)
      1 (|t| * (L + length a (b::l))) := by
  have hl := product hx (ramp_bound (edge_re a b) ((1-s)*t))
  have hr := product (ramp_bound (edge_re a b) (s*t)) (turn_bound b l t)
  have h := product (product hl (const_bound axis unit_axis)) hr
  have e₁ (k : ℝ) : k*((1-s)*t) = (1-s)*(k*t) := by ring
  have e₂ (k : ℝ) : k*(s*t) = s*(k*t) := by ring
  simp only [mul_one,ramp,e₁,e₂,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le),
    abs_of_nonneg hs.1,add_zero] at h
  unfold middle
  rw [length,show |t| * (L+(‖edge a b‖ + length b l)) =
    |t| * L+(1-s)* |t| * ‖edge a b‖+(s* |t| * ‖edge a b‖+|t| * length b l) by ring]
  exact h

/-- The removable value at index zero is forced by the edge determinant. -/
def motion (a b : Pt) (l : List Pt) (t : ℝ) (x : ℝ → H) (s k : ℝ) :=
  if k = 0 then (s * (2*t*det a b)) • axis
  else k⁻¹ • slide a b (k*t) (x k) (turn b l (k*t)) s

def piece (a b : Pt) (l : List Pt) (t : ℝ) (x : ℝ → H) (k : ℝ) :=
  if k = 0 then (2*t*det a b) • axis
  else k⁻¹ • (x k * defect a b (k*t) * turn b l (k*t))

theorem motion_deriv (a b : Pt) (l : List Pt) (t : ℝ) {x : ℝ → H} (hz : x 0 = 1)
    (s k : ℝ) :
    HasDerivAt (fun u => motion a b l t x u k)
      ((2*t*det a b) • middle a b (k*t) (x k) (turn b l (k*t)) s) s := by
  by_cases h : k = 0
  · subst k
    simpa [motion,middle,hz] using
      (((hasDerivAt_id' s).mul_const (2*t*det a b)).smul_const axis)
  · simp only [motion,ite_eq_right h]
    have he := (derivative a b (k*t) (x k) (turn b l (k*t)) s).const_smul k⁻¹
    rw [smul_smul,show k⁻¹ * (2 * (k*t) * det a b) = 2*t*det a b by field_simp] at he
    exact he

theorem piece_bound (a b : Pt) (l : List Pt) (t : ℝ) {x : ℝ → H} {L : ℝ}
    (hx : Bound x 1 (|t| * L)) (hz : x 0 = 1) :
    Bound (piece a b l t x) (2* |t| * |det a b|) (|t| * (L+length a (b::l))) := by
  intro n k
  let G := fun s : ℝ => fun i : ℝ =>
    (2*t*det a b) • middle a b (i*t) (x i) (turn b l (i*t)) s
  have hf (s : ℝ) :
      HasDerivAt (fun u => delta n (motion a b l t x u) k) (delta n (G s) k) s :=
    differentiated (G := G) n k s (motion_deriv a b l t hz s)
  have hg (s : ℝ) (hs : s ∈ Ico 0 1) : ‖delta n (G s) k‖ ≤
      2* |t| * |det a b| * (|t| * (L+length a (b::l)))^n := by
    unfold G
    rw [scale,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [one_mul] using middle_bound a b l t hx s hs n k
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hf s).hasDerivWithinAt) hg
  have e : piece a b l t x =
      (fun i => motion a b l t x 1 i - motion a b l t x 0 i) := by
    funext i
    by_cases hi : i = 0
    · simp [piece,motion,hi]
    · simp only [piece,motion,ite_eq_right hi,← smul_sub,endpoints]
  rw [e,sub]
  exact h

def slope (a : Pt) (l : List Pt) (t : ℝ) (x : ℝ → H) (k : ℝ) :=
  if k = 0 then (2*t*area a l) • axis
  else k⁻¹ • (x k * err a l (k*t))

theorem slope_bound (a : Pt) (l : List Pt) (t : ℝ) {x : ℝ → H} {L : ℝ}
    (hx : Bound x 1 (|t| * L)) (hz : x 0 = 1) :
    Bound (slope a l t x) (2 * |t| * cost a l) (|t| * (L+length a l)) := by
  induction l generalizing a x L with
  | nil =>
    have h : slope a [] t x = (fun _ => 0) := by
      funext k
      simp [slope,area,err]
    intro n k
    rw [h,zero]
    simp [cost]
  | cons b l ih =>
    let y := fun i => x i * ramp (edge a b) t i
    have h : slope a (b::l) t x = fun k =>
        piece a b l t x k + slope b l t y k := by
      funext k
      by_cases hk : k = 0
      · simp [piece,slope,area,hk,mul_add,add_smul]
      · simp only [slope,piece,ite_eq_right hk,err,mul_add,smul_add,y,ramp,mul_assoc]
    have hy : Bound y 1 (|t| * (L+‖edge a b‖)) := by
      rw [mul_add]
      simpa only [one_mul] using product hx (ramp_bound (edge_re a b) t)
    have hyz : y 0 = 1 := by simp [y,hz,ramp]
    intro n k
    rw [h,add]
    have he := piece_bound a b l t hx hz n k
    have hs := ih b hy hyz n k
    rw [add_assoc,← length] at hs
    refine (norm_add_le ..).trans ((add_le_add he hs).trans_eq ?_)
    rw [cost]
    ring

def sample (l : List Pt) (t k : ℝ) :=
  if k = 0 then (t^2 * area 0 l) • axis
  else (k⁻¹)^2 • (turn 0 l (k*t)-1)

theorem sample_deriv (l : List Pt) (t k : ℝ) :
    HasDerivAt (fun u => sample l u k) (slope 0 l t (fun _ => 1) k) t := by
  by_cases hk : k = 0
  · subst k
    simpa [sample,slope] using
      ((((hasDerivAt_id' t).pow 2).mul_const (area 0 l)).smul_const axis)
  · have hc : HasDerivAt (fun u => k*u) k t := by
      simpa using (hasDerivAt_id' t).const_mul k
    have h : HasDerivAt (fun u => turn 0 l (k*u)) (k • err 0 l (k*t)) t :=
      (full_deriv l (k*t)).scomp t hc
    simp only [sample,slope,ite_eq_right hk,one_mul]
    have h' := (h.sub_const 1).const_smul ((k⁻¹)^2)
    rw [smul_smul,show (k⁻¹)^2*k = k⁻¹ by field_simp] at h'
    exact h'

theorem difference (l : List Pt) (n : ℕ) (t k : ℝ) :
    ‖delta n (sample l t) k‖ ≤
      |t|^(n+2) * (2 * cost 0 l * (length 0 l)^n / ((n:ℝ)+2)) := by
  let g := fun u : ℝ => delta n (slope 0 l u (fun _ => 1)) k
  have df (u : ℝ) : HasDerivAt (fun v => delta n (sample l v) k) (g u) u :=
    differentiated (G := fun s => slope 0 l s (fun _ => 1)) n k u (sample_deriv l u)
  have hg (u : ℝ) : ‖g u‖ ≤ (((n+1:ℕ):ℝ)+1)* |u|^(n+1) *
      (2 * cost 0 l * (length 0 l)^n / ((n:ℝ)+2)) := by
    have h : Bound (fun _ => (1:H)) 1 (|u| * 0) := by
      rw [mul_zero]
      exact const_bound 1 norm_one
    refine (slope_bound 0 l u h rfl n k).trans_eq ?_
    rw [zero_add,mul_pow,pow_succ]
    push_cast
    have hp : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  have b := integrate_power (n+1) _ df hg t
  have h : sample l 0 = (fun _ => 0) := by
    funext i
    simp [sample]
  rwa [h,zero,sub_zero] at b

/-- The zero sample is filled with zero. No area input is used in the measurement. -/
def read (l : List Pt) (t k : ℝ) := (turn 0 l (k*t)).imI / (k*t)^2

abbrev changes (n : ℕ) (f : ℝ → ℝ) := (fwdDiff (1:ℝ))^[n] f

def center (m : ℕ) := (-1:ℝ)^m * (Nat.choose (2*m) m : ℝ)

def estimate (l : List Pt) (t : ℝ) (m : ℕ) :=
  -(changes (2*m) (read l t) (-(m:ℝ))) / center m

theorem center_abs (m : ℕ) : |center m| = (Nat.choose (2*m) m : ℝ) := by
  simp [center,abs_mul,abs_pow]

theorem central (m : ℕ) (f : ℝ → ℝ) (v : ℝ) :
    changes (2*m) (fun k => f k + if k = 0 then v else 0) (-(m:ℝ)) =
    changes (2*m) f (-(m:ℝ)) + center m * v := by
  unfold changes
  rw [fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  simp only [smul_add,Finset.sum_add_distrib,add_right_inj]
  have e (j : ℕ) : -(m:ℝ) + j • (1:ℝ) = 0 ↔ m = j := by
    rw [nsmul_eq_mul,mul_one,neg_add_eq_zero,Nat.cast_inj]
  simp_rw [e]
  have hs : m ∈ Finset.range (2*m+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem m hs]
  · simp [center,show 2*m-m=m by omega,zsmul_eq_mul]
  · intro j _ hj
    simp [Ne.symm hj]

theorem project (f : ℝ → H) (g : ℝ → ℝ) (r : ℝ) (h : ∀ k, (f k).imI = r * g k)
    (n : ℕ) (i : ℝ) :
    (delta n f i).imI = r * changes n g i := by
  induction n generalizing i with
  | zero => exact h _
  | succ n ih =>
    rw [next,QuaternionAlgebra.imI_sub,ih,ih,← mul_sub]
    unfold changes
    rw [iterate_succ_apply']
    rfl

theorem centered (l : List Pt) (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    |changes (2*m) (read l t) (-(m:ℝ)) + center m * area 0 l| ≤
       cost 0 l * (|t| * length 0 l)^(2*m) / ((m:ℝ)+1) := by
  have hi (k : ℝ) : (sample l t k).imI = t^2 *
      (read l t k + if k = 0 then area 0 l else 0) := by
    by_cases hk : k = 0
    · simp [sample,read,hk,axis]
    · simp [sample,read,hk]
      field_simp
  have h := (im_le _).trans (difference l (2*m) t (-(m:ℝ)))
  rw [project _ _ _ hi,central,abs_mul,abs_of_pos (sq_pos_of_ne_zero ht)] at h
  refine (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero ht)).mp (h.trans_eq ?_)
  rw [pow_add,sq_abs,mul_pow]
  push_cast
  have eq : 2 * (m:ℝ) + 2 = 2 * ((m:ℝ)+1) := by ring
  rw [eq]
  field_simp

theorem estimate_error (l : List Pt) (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    |area 0 l - estimate l t m| ≤
      cost 0 l * (|t| * length 0 l)^(2*m) / (((m:ℝ)+1)*Nat.choose (2*m) m) := by
  have hp : 0 < |center m| := by
    rw [center_abs]
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*m)
  have hc := abs_pos.mp hp
  rw [← center_abs,← div_div,le_div_iff₀ hp,← abs_mul]
  refine le_trans (le_of_eq ?_) (centered l m ht)
  congr 1
  unfold estimate
  field_simp
  ring

/-- Reversing the sign of the strength reflects the two in-plane components. -/
def reflect (q : H) : H := ⟨q.re,q.imI,-q.imJ,-q.imK⟩

theorem reflect_mul (p q : H) : reflect (p*q) = reflect p * reflect q := by
  apply Quaternion.ext <;> simp [reflect] <;> ring

theorem reflect_edge (a b : Pt) (t : ℝ) :
    spin (edge a b) (-t) = reflect (spin (edge a b) t) := by
  have h (r : ℝ) : (r • edge a b).re = 0 := by simp
  unfold spin
  rw [Quaternion.exp_of_re_eq_zero _ (h _),Quaternion.exp_of_re_eq_zero _ (h _),
    neg_smul,norm_neg]
  apply Quaternion.ext <;> simp [reflect,edge,vec]

theorem reflect_turn (a : Pt) (l : List Pt) (t : ℝ) :
    turn a l (-t) = reflect (turn a l t) := by
  induction l generalizing a with
  | nil => exact reflect_edge _ _ _
  | cons b l ih => rw [turn,Pi.mul_apply,Pi.mul_apply,reflect_edge,ih,reflect_mul]

theorem read_even (l : List Pt) (t k : ℝ) : read l t (-k) = read l t k := by
  unfold read
  rw [neg_mul,reflect_turn,neg_sq]
  rfl

theorem pos_index (l : List Pt) (t k : ℝ) : read l t |k| = read l t k := by
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,read_even]

open Finset in
theorem positive_samples (l : List Pt) (m : ℕ) (t : ℝ) :
    estimate l t m =
      -(∑ k ∈ range (2*m+1), ((-1 : ℤ) ^ (2*m-k) * (2*m).choose k) •
        read l t |(k:ℝ)-m|) / center m := by
  unfold estimate changes
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [pos_index,nsmul_eq_mul,mul_one,sub_eq_neg_add]

theorem two_formula (l : List Pt) (t : ℝ) :
    estimate l t 2 = (4*read l t 1 - read l t 2)/3 := by
  have hr : read l t 0 = 0 := by simp [read]
  rw [positive_samples]
  norm_num [Finset.sum_range_succ,center,hr,Nat.choose,zsmul_eq_mul]
  ring

theorem two_error (l : List Pt) {t : ℝ} (ht : t ≠ 0) :
    |area 0 l - (4*read l t 1 - read l t 2)/3| ≤ cost 0 l * (t*length 0 l)^4 / 18 := by
  have h := estimate_error l 2 ht
  rw [two_formula] at h
  refine h.trans_eq ?_
  rw [mul_pow, pow_mul |t|, sq_abs, ← pow_mul, ← mul_pow]
  norm_num [Nat.choose]

/-- Combine the strengths on each oriented triangle before taking absolute values. -/
def fan (t : ℝ) (m : ℕ) (a : Pt) : List Pt → ℝ
  | [] => 0
  | b::l => |estimate [a,b] t m| + fan t m b l

/-- Total absolute local error. This also bounds the effect of choosing
arbitrary subsets of the triangles after measurement. -/
def loss (t : ℝ) (m : ℕ) (a : Pt) : List Pt → ℝ
  | [] => 0
  | b::l => |det a b - estimate [a,b] t m| + loss t m b l

theorem fan_le_loss (t : ℝ) (m : ℕ) (a : Pt) (l : List Pt) :
    |cost a l - fan t m a l| ≤ loss t m a l := by
  induction l generalizing a with
  | nil => simp [cost,fan,loss]
  | cons b l ih =>
    rw [cost,fan,loss,add_sub_add_comm]
    have ha : abs (|det a b| - |estimate [a,b] t m|) ≤ |det a b - estimate [a,b] t m| := by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (det a b) (estimate [a,b] t m)
    exact (abs_add_le ..).trans (add_le_add ha (ih b))

theorem loss_bound (a : Pt) (l : List Pt) (m : ℕ) {t L : ℝ} (ht : t ≠ 0)
    (hL : ‖vec a‖ + length a l ≤ L) :
    loss t m a l ≤ cost a l * (|t| * L)^(2*m) / (((m:ℝ)+1)*Nat.choose (2*m) m) := by
  induction l generalizing a with
  | nil => simp [cost,loss]
  | cons b l ih =>
    have hl : 0 ≤ length 0 [a,b] := (norm_nonneg _).trans (to_origin ..)
    have hp := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) hl)
      (mul_le_mul_of_nonneg_left ((triangle_length a b l).trans hL) (abs_nonneg t)) (2*m)
    have he := estimate_error [a,b] m ht
    have hd : area 0 [a,b] = det a b := by simp [area,det]
    have hc : cost 0 [a,b] = |det a b| := by simp [cost,det]
    rw [hc,hd] at he
    rw [loss,cost,add_mul,add_div]
    exact add_le_add (he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) (by positivity)))
      (ih b ((length_drop a b l).trans hL))

theorem fan_error (l : List Pt) (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    |cost 0 l - fan t m 0 l| ≤
      cost 0 l * (|t| * length 0 l)^(2*m) / (((m:ℝ)+1)*Nat.choose (2*m) m) :=
  (fan_le_loss ..).trans (loss_bound 0 l m ht (by simp))

theorem fan_two (l : List Pt) {t : ℝ} (ht : t ≠ 0) (hs : |t| * length 0 l ≤ 1/2) :
    |cost 0 l - fan t 2 0 l| ≤ cost 0 l / 288 := by
  have hl := (norm_nonneg _).trans (to_origin 0 l)
  have hb := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) hl) hs (2*2)
  refine (fan_error l 2 ht).trans ?_
  have he := mul_le_mul_of_nonneg_left hb (cost_nonneg 0 l)
  refine (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤
    (((2:ℕ):ℝ)+1) * Nat.choose (2*2) 2)).trans_eq ?_
  norm_num [Nat.choose]
  ring

/-- A squared estimate for the central coefficient, including m = 0. -/
theorem central_lower (m : ℕ) :
    ((4:ℝ)^m)^2 ≤ (4*(m:ℝ)+1)*(Nat.centralBinom m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : ((m:ℝ)+1) * (Nat.centralBinom (m+1):ℝ) =
        2 * (2*(m:ℝ)+1) * (Nat.centralBinom m:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    push_cast
    refine (mul_le_mul_iff_right₀ (by positivity : 0 < ((m:ℝ)+1)^2)).mp ?_
    rw [pow_succ (4:ℝ) m]
    have he := congrArg (fun x : ℝ => x^2) hr
    rw [mul_pow] at he
    have hi := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (16:ℝ)*((m:ℝ)+1)^2)
    linarith only [hi, congrArg (fun z : ℝ => (4*((m:ℝ)+1)+1)*z) he,
      sq_nonneg (Nat.centralBinom m:ℝ)]

/-- At and below the endpoint, 4q² ≤ m+1 suffices for error at most V/q. -/
theorem budget {m : ℕ} {S V q : ℝ} (hS : 0 ≤ S) (hs : S ≤ 2) (hv : 0 ≤ V)
    (hq : 0 < q) (hm : 4*q^2 ≤ (m:ℝ)+1) :
    V * S^(2*m) / (((m:ℝ)+1) * Nat.choose (2*m) m) ≤ V/q := by
  have hc : 0 < (Nat.centralBinom m:ℝ) := by exact_mod_cast Nat.centralBinom_pos m
  rw [← Nat.centralBinom_eq_two_mul_choose]
  have h₁ : q^2 * (4*(m:ℝ)+1) ≤ ((m:ℝ)+1)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ (m:ℝ)+1),
      sq_nonneg q]
  have h₂ : (4:ℝ)^m * q ≤ ((m:ℝ)+1) * (Nat.centralBinom m:ℝ) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_right (central_lower m) (sq_nonneg q)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Nat.centralBinom m:ℝ)))
  have h₃ : S^(2*m) ≤ (4:ℝ)^m := by
    refine (pow_le_pow_left₀ hS hs (2*m)).trans_eq ?_
    rw [pow_mul]
    norm_num
  rw [div_le_div_iff₀ (by positivity) hq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₃ hq.le).trans h₂) hv

open Filter in
theorem recover {x : ℕ → ℝ} {Y S V : ℝ} (hS : 0 ≤ S) (hs : S ≤ 2) (hv : 0 ≤ V)
    (h : ∀ m, |Y - x m| ≤ V * S^(2*m) / (((m:ℝ)+1)*Nat.choose (2*m) m)) :
    Tendsto x atTop (nhds Y) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  let q := V/ε + 1
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4*q^2)
  refine ⟨n, fun m hm => ?_⟩
  have hm' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  rw [Real.dist_eq,abs_sub_comm]
  refine ((h m).trans (budget hS hs hv hq (by linarith))).trans_lt ?_
  rw [div_lt_iff₀ hq]
  unfold q
  field_simp
  linarith

open Filter in
theorem signed_limit (l : List Pt) {t : ℝ} (ht : t ≠ 0) (hs : |t| * length 0 l ≤ 2) :
    Tendsto (estimate l t) atTop (nhds (area 0 l)) :=
  recover (mul_nonneg (abs_nonneg t) ((norm_nonneg _).trans (to_origin ..)))
    hs (cost_nonneg 0 l) (fun m => estimate_error l m ht)

open Filter in
theorem unsigned_limit (l : List Pt) {t : ℝ} (ht : t ≠ 0) (hs : |t| * length 0 l ≤ 2) :
    Tendsto (fun m => fan t m 0 l) atTop (nhds (cost 0 l)) :=
  recover (mul_nonneg (abs_nonneg t) ((norm_nonneg _).trans (to_origin ..)))
    hs (cost_nonneg 0 l) (fun m => fan_error l m ht)

#print axioms central_lower
#print axioms budget
#print axioms signed_limit
#print axioms unsigned_limit
#print axioms fan_two
#print axioms product
#print axioms ramp_bound
#print axioms piece_bound
#print axioms slope_bound
#print axioms difference
#print axioms centered
#print axioms estimate_error
#print axioms positive_samples
#print axioms two_formula
#print axioms two_error
#print axioms loss_bound
#print axioms fan_error

end FieldTarget.Spire.Orders.RotationArea.Samples
