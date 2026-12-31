import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Polynomial
noncomputable section
namespace OrbReverse30
abbrev Q := Quaternion ℝ
def form (e p n : ℝ) : Q := ⟨e,0,-(p+n),√3*(p-n)⟩
def axis (x : ℝ) : Q := ⟨0,x,0,0⟩
structure Block where
  f : Q[X]
  e : ℝ
  p : ℝ
  n : ℝ
  hp : 0 ≤ p
  hn : 0 ≤ n
  h0 : f.coeff 0 = 1
  h1 : f.coeff 1 = 0
  h2 : f.coeff 2 = form e p n

def prod (l : List Block) := (l.map Block.f).prod
def P (l : List Block) := (l.map Block.p).sum
def N (l : List Block) := (l.map Block.n).sum
def E (l : List Block) := (l.map Block.e).sum
def signed : List Block → ℝ
  | [] => 0
  | a::l => a.p*N l - a.n*P l + signed l

theorem data (l : List Block) :
    (prod l).coeff 0 = 1 ∧ (prod l).coeff 1 = 0 ∧
    (prod l).coeff 2 = form (E l) (P l) (N l) ∧ 0 ≤ P l ∧ 0 ≤ N l := by
  induction l with
  | nil =>
    have he : prod [] = 1 := rfl
    rw [he, coeff_one, coeff_one, coeff_one]
    simp [form, E,P,N]
  | cons a l ih =>
    obtain ⟨z,o,t,hp,hn⟩ := ih
    rw [show prod (a::l) = a.f * prod l from rfl]
    refine ⟨?_,?_,?_,add_nonneg a.hp hp, add_nonneg a.hn hn⟩
    all_goals norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, a.h0,a.h1,a.h2,z,o,t]
    ext <;> simp [form,E,P,N] <;> ring

theorem four {f g : Q[X]} (a : f.coeff 0 = 1) (b : g.coeff 0 = 1)
    (c : f.coeff 1 = 0) (d : g.coeff 1 = 0) :
    (f*g).coeff 4 = g.coeff 4 + f.coeff 2*g.coeff 2 + f.coeff 4 := by
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, a,b,c,d]

theorem reverse (l : List Block) :
    (prod l).coeff 4 - (prod l.reverse).coeff 4 = axis (4*√3*signed l) := by
  induction l with
  | nil => simp [signed,axis]
  | cons a l ih =>
    obtain ⟨z,o,t,_⟩ := data l
    obtain ⟨z',o',t',_⟩ := data l.reverse
    have tr : (prod l.reverse).coeff 2 = form (E l) (P l) (N l) := by
      simpa [P,N,E,List.map_reverse] using t'
    rw [show prod (a::l) = a.f * prod l from rfl,
      show prod (a::l).reverse = prod l.reverse * a.f by simp [prod],
      four a.h0 z a.h1 o, four z' a.h0 o' a.h1,t,tr,a.h2,
      show (prod l).coeff 4 = axis (4*√3*signed l) + (prod l.reverse).coeff 4 from
        sub_eq_iff_eq_add.mp ih]
    ext <;> simp [axis,form,signed] <;> ring

theorem bound (l : List Block) : |signed l| ≤ P l * N l := by
  induction l with
  | nil => simp [signed,P,N]
  | cons a l ih =>
    obtain ⟨_,_,_,hp,hn⟩ := data l
    rw [signed, show P (a::l) = a.p + P l from rfl, show N (a::l) = a.n + N l from rfl]
    apply (abs_add_le _ _).trans
    have hu := abs_sub_le (a.p*N l) 0 (a.n*P l)
    rw [sub_zero,zero_sub,abs_neg, abs_of_nonneg (mul_nonneg a.hp hn),
      abs_of_nonneg (mul_nonneg a.hn hp)] at hu
    linarith only [ih,hu,mul_nonneg a.hp a.hn]

theorem reverse_bound (l : List Block) :
    |((prod l).coeff 4 - (prod l.reverse).coeff 4).imI| ≤ 4*√3*P l*N l := by
  rw [reverse]
  change |4*√3*signed l| ≤ _
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*√3 by positivity), mul_assoc (4*√3)]
  exact mul_le_mul_of_nonneg_left (bound l) (by positivity)

theorem midpoint (A B : List Block) (h k u v r s : ℝ) (hh : 0 < h) (hk : 0 < k)
    (ha : P A - N A = h*(u-(u+v)/2)) (hb : P B - N B = k*(v-(u+v)/2))
    (hc : P A + N A = h*r) (hd : P B + N B = k*s) :
    ((prod A * prod B).coeff 4 - (prod B * prod A).coeff 4).imI / (√3*h*k) =
    (u-v)*(r+s) := by
  obtain ⟨za,oa,ta,_⟩ := data A
  obtain ⟨zb,ob,tb,_⟩ := data B
  rw [four za zb oa ob, four zb za ob oa, ta,tb]
  simp only [Quaternion.imI_sub,Quaternion.imI_add,Quaternion.imI_mul,form,ha,hb,hc,hd]
  field_simp
  <;> ring

#print axioms data
#print axioms four
#print axioms reverse
#print axioms bound
#print axioms reverse_bound
#print axioms midpoint
def line (z : Q) : Q[X] := 1 + C z * X
def side (y : ℝ) : Q := ⟨0,0,√3*y/2,|y|/2⟩
def rect (x y : ℝ) : Q[X] :=
  line (axis x) * line (side y) * line (-axis x) * line (-side y)

theorem line_mul (f : Q[X]) (z : Q) (n : ℕ) :
    (f*line z).coeff (n+1) = f.coeff (n+1) + f.coeff n*z := by
  rw [line,mul_add,mul_one,← mul_assoc,coeff_add,coeff_mul_X,coeff_mul_C]

theorem line_zero (f : Q[X]) (z : Q) :
    (f*line z).coeff 0 = f.coeff 0 := by
  rw [line,mul_add,mul_one,← mul_assoc,coeff_add,coeff_mul_X_zero,add_zero]

theorem rectangle (x y : ℝ) :
    (rect x y).coeff 0 = 1 ∧ (rect x y).coeff 1 = 0 ∧
    (rect x y).coeff 2 = form (x^2+y^2) (x*(|y|+y)/2) (x*(|y|-y)/2) := by
  unfold rect
  simp only [line_mul _ _ 1, line_mul _ _ 0, line_zero]
  have hh : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num [line, coeff_add, coeff_C_mul_X, coeff_one]
  all_goals
    try constructor
  all_goals ext <;> simp [axis,side,form] <;>
    ring_nf <;> simp [hh, sq_abs] <;> ring

def tile (x y : ℝ) (hx : 0 ≤ x) : Block where
  f := rect x y
  e := x^2+y^2
  p := x*(|y|+y)/2
  n := x*(|y|-y)/2
  hp := div_nonneg (mul_nonneg hx (by linarith [neg_le_abs y])) (by norm_num)
  hn := div_nonneg (mul_nonneg hx (sub_nonneg.mpr (le_abs_self y))) (by norm_num)
  h0 := (rectangle x y).1
  h1 := (rectangle x y).2.1
  h2 := (rectangle x y).2.2
#print axioms rectangle
#print axioms tile
end OrbReverse30
