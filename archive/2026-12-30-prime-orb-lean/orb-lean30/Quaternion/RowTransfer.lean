import Orders
import Mean
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset Real OrbWeights30
noncomputable section
namespace OrbRows30

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)

theorem nonneg (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (t : ℝ) :
    0 ≤ loss s w z t := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem minimal (s : Finset ι) (hs : 0 < mass s w) (t : ℝ) :
    V w z s ≤ loss s w z t := by
  rw [linear_fit w z s hs]
  exact le_add_of_nonneg_right (by positivity)

def mid (a b : Finset ι) :=
  (mass a w*fit a w z + mass b w*fit b w z)/(mass a w+mass b w)

/-- Common slope formula even if observations occur in both lists. -/
theorem paired (a b : Finset ι) (ha : 0 < mass a w) (hb : 0 < mass b w) :
    loss a w z (mid w z a b) + loss b w z (mid w z a b) =
      V w z a + V w z b + E w z a b := by
  rw [linear_fit w z a ha,linear_fit w z b hb]
  unfold E h mid
  field_simp
  ring

theorem covering (hw : ∀ i, 0 ≤ w i) (a b q f : Finset ι) (hq : 0 < mass q w)
    (hsub : q ⊆ (a ∪ b) ∪ f) (t : ℝ) :
    V w z q + loss (a ∩ b) w z t ≤ loss a w z t + loss b w z t + loss f w z t := by
  have hsum (s u : Finset ι) :
      loss (s ∪ u) w z t + loss (s ∩ u) w z t = loss s w z t + loss u w z t :=
    sum_union_inter
  have hle : loss q w z t ≤ loss ((a ∪ b) ∪ f) w z t :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)
  linarith [minimal w z q hq t,hsum a b,hsum (a ∪ b) f,nonneg w z hw ((a ∪ b) ∩ f) t]

/-- Rows-union (326), retaining the overlap credit, and Rows-right (327). -/
theorem two_rows (hw : ∀ i, 0 ≤ w i) (a b q f : Finset ι) (hq : 0 < mass q w)
    (ha : 0 < mass a w) (hb : 0 < mass b w) (hsub : q ⊆ (a ∪ b) ∪ f) :
    V w z q ≤ V w z a + V w z b + J w z a b - loss (a ∩ b) w z (mid w z a b) +
      loss f w z (mid w z a b) ∧
    V w z q ≤ V w z a + V w z b + mass a w * |K w z a b| + loss f w z (fit b w z) := by
  have h := covering w z hw a b q f hq hsub
  constructor
  · linarith only [h (mid w z a b),paired w z a b ha hb,(link w z a b hw ha hb).2.1]
  · have hh := h (fit b w z)
    rw [linear_fit w z a ha,sub_sq_comm] at hh
    change _ ≤ V w z a + _ + V w z b + _ at hh
    linarith only [hh,nonneg w z hw (a ∩ b) (fit b w z),
      mul_le_mul_of_nonneg_left (kj w z a b hw ha hb) ha.le]

/-- Rows-count overlap estimate, without using any information about q's mean. -/
theorem overlap_count (hw : ∀ i, 0 ≤ w i) (a b q : Finset ι) (hq : 0 < mass q w)
    (ha : 0 < mass a w) (hsub : q ⊆ a ∪ b)
    {r : ℝ} (hr : 0 ≤ r) (hfrac : mass a w ≤ r*mass (a ∩ b) w) :
    V w z q ≤ (1+2*r)*(V w z a+V w z b) := by
  have h := OrbChain30.overlap w (fun _ => 1) z hw a b (fit a w z) (fit b w z) 1 one_pos
  simp only [OrbChain30.H,OrbChain30.loss,one_pow,mul_one,one_mul] at h
  change mass (a ∩ b) w * (fit a w z-fit b w z)^2 ≤ (1+1)*(V w z a+V w z b) at h
  have hle : loss q w z (fit b w z) ≤ loss (a ∪ b) w z (fit b w z) :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)
  have hu : loss (a ∪ b) w z (fit b w z) + loss (a ∩ b) w z (fit b w z) =
      loss a w z (fit b w z) + V w z b := sum_union_inter
  rw [linear_fit w z a ha,sub_sq_comm] at hu
  linarith only [minimal w z q hq (fit b w z),hle,hu,nonneg w z hw (a ∩ b) (fit b w z),
    mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_right hfrac (sq_nonneg (fit a w z-fit b w z))]

/-- When both successful rows cost at most D and the mass ratio is at most C D. -/
theorem count_power (hw : ∀ i, 0 ≤ w i) (a b q : Finset ι) (hq : 0 < mass q w)
    (ha : 0 < mass a w) (hsub : q ⊆ a ∪ b) {D C : ℝ} (hd : 1 ≤ D) (hc : 0 ≤ C)
    (hfrac : mass a w ≤ C*D*mass (a ∩ b) w) (hv : V w z a ≤ D) (hv' : V w z b ≤ D) :
    V w z q ≤ (2+4*C)*D^2 := by
  have h0 : 0 < D := by linarith
  refine (overlap_count w z hw a b q hq ha hsub (by positivity) hfrac).trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add hv hv') (show 0 ≤ 1+2*(C*D) by positivity)
  nlinarith

theorem limit_cost (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (hs : 0 < mass s w) (c : ℝ) :
    let d := |fit s w z-c|
    let P := mass s w*d^2
    let W := mass s w*d*(rho s w z ((fit s w z+c)/2)+d/2)
    P ≤ W ∧ W ≤ P+√(P*V w z s) ∧
      loss s w z c ≤ V w z s+W ∧ V w z s+W ≤ 3/2*loss s w z c := by
  intro d P W
  have hd : 0 ≤ d := abs_nonneg _
  have hp : 0 ≤ P := by unfold P; positivity
  have hv : 0 ≤ V w z s := nonneg w z hw s _
  have he : |fit s w z-(fit s w z+c)/2| = d/2 := by
    rw [show fit s w z-(fit s w z+c)/2 = (fit s w z-c)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := rho_lower s w z (fun i _ => hw i) hs ((fit s w z+c)/2)
  have hu := shift_upper s w z (fun i _ => hw i) hs (fit s w z) ((fit s w z+c)/2)
  rw [he] at hl hu
  have h1 : P ≤ W := by
    unfold P W
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ mass s w*d by positivity)]
  have h2 : W ≤ P+√(P*V w z s) := by
    have hh : √(P*V w z s) = mass s w*d*√(V w z s / mass s w) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      unfold P
      field_simp
    rw [hh]
    unfold P W
    change _ ≤ d/2+√(V w z s / mass s w) at hu
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ mass s w*d by positivity)]
  have h3 : loss s w z c = V w z s+P := by
    rw [linear_fit w z s hs,sub_sq_comm]
    unfold P d
    rw [sq_abs]
  have h4 : √(P*V w z s) ≤ (P+V w z s)/2 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith [sq_nonneg (P-V w z s)]
  exact ⟨h1,h2,by linarith,by linarith⟩

#print axioms two_rows
#print axioms overlap_count
#print axioms count_power
#print axioms limit_cost

/-- A stronger constant for the final comparison in Rows-gaps. -/
theorem joint (hw : ∀ i, 0 ≤ w i) (a b : Finset ι)
    (ha : 0 < mass a w) (hb : 0 < mass b w) (c : ℝ) :
    J w z a b ≤ loss a w z c + loss b w z c := by
  have hid : loss a w z c + loss b w z c =
      V w z a + V w z b + E w z a b +
        (mass a w + mass b w)*(c-mid w z a b)^2 := by
    rw [linear_fit w z a ha,linear_fit w z b hb]
    unfold E h mid
    field_simp
    ring
  rw [hid]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have hv : 0 ≤ V w z a + V w z b := add_nonneg (nonneg w z hw a _) (nonneg w z hw b _)
  obtain ⟨he,_,hj⟩ := link w z a b hw ha hb
  apply le_of_sq_le_sq _ (add_nonneg hv he)
  nlinarith [sq_nonneg (V w z a+V w z b)]

theorem move (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (u v : ℝ) :
    loss s w z v ≤ 2*loss s w z u + 2*mass s w*(u-v)^2 := by
  unfold loss mass
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_nonneg (hw i) (sq_nonneg (z i-2*u+v))]

theorem gap (hw : ∀ i, 0 ≤ w i) (a b q f : Finset ι) (hq : 0 < mass q w)
    (ha : 0 < mass a w) (hb : 0 < mass b w) (hsub : q ⊆ (a ∪ b) ∪ f)
    {r : ℝ} (hr : 0 ≤ r) (hfrac : mass f w ≤ r*h w a b) :
    V w z q ≤ V w z a + V w z b + (1+2*r)*J w z a b + 2*loss f w z (fit a w z) := by
  have hm : fit a w z-mid w z a b = mass b w/(mass a w+mass b w)*(fit a w z-fit b w z) := by
    unfold mid; field_simp; ring
  have hma : 0 ≤ mass f w := sum_nonneg fun i _ => hw i
  have hdist : (fit a w z-mid w z a b)^2 ≤ (fit a w z-fit b w z)^2 := by
    rw [hm,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)))
  have h1 := mul_le_mul hfrac hdist (sq_nonneg _) (hma.trans hfrac)
  have h2 := mul_le_mul_of_nonneg_left (link w z a b hw ha hb).2.1 hr
  unfold E at h2
  linarith only [(two_rows w z hw a b q f hq ha hb hsub).1,h1,h2,
    move w z hw f (fit a w z) (mid w z a b),nonneg w z hw (a ∩ b) (mid w z a b)]

#print axioms joint
#print axioms gap

end OrbRows30

open OrbMean30.Quad
namespace OrbQuad30

variable {ι κ : Type*} (D C : Finset ι) (w z : ι → ℝ) (φ : ι → ι → ℝ)

def interp (u : ι → ℝ) (x : ι) := ∑ i ∈ C, φ i x * u i
def weights (i : ι) := ∑ x ∈ D, w x * φ i x

/-- The mesh is specified independently of the data and of the masses.
Each consecutive progression interval is a string of l steps. -/
structure Mesh (D C : Finset ι) (φ : ι → ι → ℝ) (e : Finset κ) where
  a : ι
  b : ι
  l : κ → ℕ
  point : κ → ℕ → ι
  pos : ∀ j ∈ e, 0 < l j
  mem : ∀ j ∈ e, ∀ i ≤ l j, point j i ∈ D
  pack : ∀ F : ι → ℝ, ∑ x ∈ D, F x =
    (F a + F b)/2 + ∑ j ∈ e, trap (l j) (fun i => F (point j i))
  ends : ∀ F : ι → ℝ, interp C φ F a = F a ∧ interp C φ F b = F b
  piece : ∀ F : ι → ℝ, ∀ j ∈ e, ∀ i ≤ l j,
    interp C φ F (point j i) = line (F (point j 0))
      ((F (point j (l j)) - F (point j 0))/l j) i
  unity : ∀ x ∈ D, ∑ i ∈ C, φ i x = 1

theorem transport (F : ι → ℝ) :
    ∑ i ∈ C, weights D w φ i * F i = ∑ x ∈ D, w x * interp C φ F x := by
  simp only [weights,interp,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem restore {e : Finset κ} (M : Mesh D C φ e) :
    mass C (weights D w φ) = mass D w := by
  unfold mass weights
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,M.unity i hi,mul_one]

theorem trap_congr {l : ℕ} {f g : ℕ → ℝ} (he : ∀ i ≤ l, f i = g i) : trap l f = trap l g := by
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  rw [he i hl.le,he (i+1) hl]

theorem weighted_mesh {e : Finset κ} (M : Mesh D C φ e) (hw : ∀ x, 0 ≤ w x)
    {m R : ℝ} (hm : 0 < m) (hr : 1 ≤ R)
    (hb : ∀ i ∈ D, m ≤ w i ∧ w i ≤ R*m) (F : ι → ℝ) :
    energy D w (interp C φ F) ≤ ∑ i ∈ C, weights D w φ i * F i^2 ∧
    (∑ i ∈ C, weights D w φ i * F i^2) ≤ 3*R*energy D w (interp C φ F) := by
  let f := fun x => w x * (interp C φ F x)^2
  let g := fun x => w x * interp C φ (fun y => F y^2) x
  have ends : (g M.a + g M.b)/2 = (f M.a + f M.b)/2 := by
    unfold g f
    rw [(M.ends F).1,(M.ends F).2,(M.ends (fun y => F y ^ 2)).1,(M.ends (fun y => F y ^ 2)).2]
  have step (j : κ) (hj : j ∈ e) :
      trap (M.l j) (fun i => f (M.point j i)) ≤ trap (M.l j) (fun i => g (M.point j i)) ∧
      trap (M.l j) (fun i => g (M.point j i)) ≤ 3*R*trap (M.l j) (fun i => f (M.point j i)) := by
    let v := F (M.point j 0)
    let u := F (M.point j (M.l j))
    let H := fun i => w (M.point j i)
    have h := weighted (M.l j) (M.pos j hj) v u H hm (fun i hi => hb _ (M.mem j hj i hi))
    dsimp only at h
    rw [mul_div_cancel_right₀ _ hm.ne'] at h
    have h1 : trap (M.l j) (fun i => f (M.point j i)) =
        integrate (M.l j) H (fun i => line v ((u-v)/M.l j) i ^ 2) := by
      apply trap_congr
      intro i hi
      unfold f
      rw [M.piece F j hj i hi]
    have h2 : trap (M.l j) (fun i => g (M.point j i)) =
        integrate (M.l j) H (line (v^2) ((u^2-v^2)/M.l j)) := by
      apply trap_congr
      intro i hi
      unfold g
      rw [M.piece (fun y => F y^2) j hj i hi]
    rw [h1,h2]
    exact h
  rw [transport D C w φ (fun i => F i^2)]
  change (∑ x ∈ D, f x) ≤ ∑ x ∈ D, g x ∧ (∑ x ∈ D, g x) ≤ 3*R*∑ x ∈ D, f x
  rw [M.pack f,M.pack g,ends,mul_add,mul_sum]
  have hn (x) : 0 ≤ f x := mul_nonneg (hw x) (sq_nonneg _)
  exact ⟨add_le_add le_rfl (sum_le_sum fun j hj => (step j hj).1),
    add_le_add (le_mul_of_one_le_left (by have := hn M.a; have := hn M.b; positivity)
      (by linarith)) (sum_le_sum fun j hj => (step j hj).2)⟩

theorem quadrature {e : Finset κ} (M : Mesh D C φ e) (hw : ∀ x, 0 ≤ w x)
    {m R : ℝ} (hm : 0 < m) (hr : 1 ≤ R)
    (hb : ∀ i ∈ D, m ≤ w i ∧ w i ≤ R*m) (t : ℝ) :
    let p := interp C φ z
    loss D w p t ≤ loss C (weights D w φ) z t ∧
    loss C (weights D w φ) z t ≤ 3*R*loss D w p t ∧
    |√(loss D w z t)-√(loss D w p t)| ≤ √(energy D w (fun i => z i-p i)) := by
  intro p
  have he : energy D w (interp C φ (fun i => z i-t)) = loss D w p t := by
    apply sum_congr rfl
    intro x hx
    unfold p interp
    simp only [mul_sub,sum_sub_distrib,← sum_mul,M.unity x hx,one_mul]
  have hh := weighted_mesh D C w φ M hw hm hr hb (fun i => z i-t)
  rw [he] at hh
  refine ⟨hh.1,hh.2,?_⟩
  have h := stability D w (fun i => z i-t) (fun i => p i-t) (fun i _ => hw i)
  simp only [sub_sub_sub_cancel_right] at h
  exact h
#print axioms restore
#print axioms quadrature

theorem ratio (x : ι → ℝ) {A R : ℝ} (s : ℝ) (ha : 0 < A) (hr : 0 < R)
    (hx : ∀ i ∈ D, R ≤ x i ∧ x i ≤ 4*R)
    (hw : ∀ i ∈ D, w i = A*(x i)^s/x i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i ∈ D, m ≤ w i ∧ w i ≤ 4^|s-1| * m := by
  have he (i) (hi : i ∈ D) : w i = A*(x i)^(s-1) := by
    rw [hw i hi,Real.rpow_sub_one (hr.trans_le (hx i hi).1).ne',mul_div_assoc]
  rcases le_total 0 (s-1) with h|h
  · refine ⟨A*R^(s-1),by positivity,?_⟩
    intro i hi
    rw [he i hi,abs_of_nonneg h]
    refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (hx i hi).1 h) ha.le,?_⟩
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (hr.trans_le (hx i hi).1).le (hx i hi).2 h) ha.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le]
    ring
  · refine ⟨A*(4*R)^(s-1),by positivity,?_⟩
    intro i hi
    rw [he i hi,abs_of_nonpos h]
    refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hr.trans_le (hx i hi).1) (hx i hi).2 h) ha.le,?_⟩
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (hx i hi).1 h)
      ha.le).trans_eq ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le]
    have hp : (0:ℝ) < 4^(s-1) := by positivity
    field_simp

/-- Rows-massineq including both outer half-weights. -/
theorem rows_quadrature {e : Finset κ} (M : Mesh D C φ e) (hw : ∀ i, 0 ≤ w i)
    (x : ι → ℝ) {A R : ℝ} (s : ℝ) (ha : 0 < A) (hr : 0 < R)
    (hx : ∀ i ∈ D, R ≤ x i ∧ x i ≤ 4*R) (h : ∀ i ∈ D, w i = A*(x i)^s/x i) (t : ℝ) :
    let p := interp C φ z
    loss D w p t ≤ loss C (weights D w φ) z t ∧
    loss C (weights D w φ) z t ≤ 3*4^|s-1| * loss D w p t ∧
    |√(loss D w z t)-√(loss D w p t)| ≤ √(energy D w (fun i => z i-p i)) := by
  obtain ⟨m,hm,hb⟩ := ratio D w x s ha hr hx h
  exact quadrature D C w z φ M hw hm (Real.one_le_rpow (by norm_num) (abs_nonneg _)) hb t
#print axioms rows_quadrature

end OrbQuad30

namespace OrbGroup30
variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)

def key (c τ : ℝ) (i : ι) : Bool × ℕ :=
  (decide (c ≤ z i),Classical.choose
    (exists_nat_pow_near (le_max_left 1 (|z i-c|/τ)) (by norm_num : (1:ℝ)<2)))

def keep (s : Finset ι) (c τ : ℝ) := s.filter (fun i => τ ≤ |z i-c|)
def cells (s : Finset ι) (c τ : ℝ) :=
  let u := keep z s c τ
  (u.image (key z c τ)).image (fun k => u.filter (fun i => key z c τ i = k))
def T (s b : Finset ι) (τ : ℝ) :=
  ∑ a ∈ cells z s (fit b w z) τ, mass a w * |K w z a b|

theorem interval {c τ : ℝ} (ht : 0 < τ) (i : ι) (hi : τ ≤ |z i-c|) :
    2^(key z c τ i).2*τ ≤ |z i-c| ∧ |z i-c| < 2*(2^(key z c τ i).2*τ) := by
  have h := Classical.choose_spec
    (exists_nat_pow_near (le_max_left 1 (|z i-c|/τ)) (by norm_num : (1:ℝ)<2))
  change 2^(key z c τ i).2 ≤ max 1 (|z i-c|/τ) ∧
    max 1 (|z i-c|/τ) < 2^((key z c τ i).2+1) at h
  rw [max_eq_right ((one_le_div ht).mpr hi),le_div_iff₀ ht,div_lt_iff₀ ht,pow_succ] at h
  exact ⟨h.1,by linarith [h.2]⟩

theorem split (s : Finset ι) (c τ : ℝ) (f : ι → ℝ) :
    ∑ i ∈ s, f i = (∑ a ∈ cells z s c τ, ∑ i ∈ a, f i) +
      ∑ i ∈ s with ¬ τ ≤ |z i-c|, f i := by
  let u := keep z s c τ
  let k := key z c τ
  let fiber := fun v => u.filter (fun i => k i = v)
  have hinj : Set.InjOn fiber ↑(u.image k) := by
    intro v hv v' _ he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hmem : i ∈ fiber (k i) := mem_filter.mpr ⟨hi,rfl⟩
    rw [he] at hmem
    exact (mem_filter.mp hmem).2
  have h0 : (∑ a ∈ cells z s c τ, ∑ i ∈ a, f i) = ∑ i ∈ u, f i := by
    change (∑ a ∈ (u.image k).image fiber, ∑ i ∈ a, f i) = _
    rw [sum_image hinj]
    exact sum_fiberwise_of_maps_to (fun i => mem_image_of_mem k) f
  rw [h0]
  exact (sum_filter_add_sum_filter_not s (fun i => τ ≤ |z i-c|) f).symm

theorem actual_groups (s b : Finset ι) {τ : ℝ} (ht : 0 < τ)
    (hw : ∀ i, 0 < w i) (hb : 0 < mass b w) :
    loss s w z (fit b w z) ≤ 9/8*T w z s b τ + mass s w*τ^2 ∧
    T w z s b τ ≤ loss s w z (fit b w z) +
      √(loss s w z (fit b w z)*mass s w*V w z b/mass b w) := by
  let c := fit b w z
  let D := s.filter (fun i => ¬ τ ≤ |z i-c|)
  apply groups s w z (fun i => (hw i).le) b hb (cells z s c τ) D τ (split z s c τ)
  · intro i hi
    exact le_of_not_ge (mem_filter.mp hi).2
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact sum_pos (fun i _ => hw i) ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    refine ⟨2^k.2*τ,?_⟩
    have hh (i) (hi : i ∈ (keep z s c τ).filter (fun i => key z c τ i = k)) :
        (2^k.2*τ ≤ |z i-c| ∧ |z i-c| < 2*(2^k.2*τ)) ∧ decide (c ≤ z i) = k.1 := by
      obtain ⟨hu,he⟩ := mem_filter.mp hi
      rw [← he]
      exact ⟨interval z ht i (mem_filter.mp hu).2,rfl⟩
    cases he : k.1
    · right
      intro i hi
      obtain ⟨h1,h2⟩ := hh i hi
      rw [he,decide_eq_false_iff_not] at h2
      rw [abs_of_neg (by linarith : z i-c < 0)] at h1
      unfold c at *
      constructor <;> linarith
    · left
      intro i hi
      obtain ⟨h1,h2⟩ := hh i hi
      rw [he,decide_eq_true_eq] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
      exact ⟨h1.1,h1.2.le⟩

theorem self_bound (s : Finset ι) {τ : ℝ} (ht : 0 < τ)
    (hw : ∀ i, 0 < w i) (hs : 0 < mass s w) :
    V w z s ≤ 9/8*T w z s s τ + mass s w*τ^2 ∧ T w z s s τ ≤ 2*V w z s := by
  have h := actual_groups w z s s ht hw hs
  have v : 0 ≤ V w z s := sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  change V w z s ≤ _ ∧ T w z s s τ ≤ V w z s+√(V w z s*mass s w*V w z s/mass s w) at h
  rw [show V w z s*mass s w*V w z s/mass s w = V w z s ^ 2 by field_simp,
    Real.sqrt_sq v] at h
  exact ⟨h.1,by linarith [h.2]⟩
#print axioms actual_groups
#print axioms self_bound

end OrbGroup30
