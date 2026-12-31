import Weights
import Chain
open Finset Polynomial
noncomputable section
namespace OrbReverse30
theorem three (l : List Block) : (prod l).coeff 3 = (l.map (fun b => b.f.coeff 3)).sum := by
  induction l with
  | nil =>
    have he : prod [] = 1 := rfl
    rw [he,coeff_one]
    simp
  | cons a l ih =>
    obtain ⟨z,o,_⟩ := data l
    rw [show prod (a::l) = a.f * prod l from rfl]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, a.h0,a.h1,z,o,ih,add_comm]

theorem perm {l k : List Block} (h : l.Perm k) (n : ℕ) (hn : n < 4) :
    (prod l).coeff n = (prod k).coeff n := by
  obtain ⟨a,b,c,_⟩ := data l
  obtain ⟨u,v,w,_⟩ := data k
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · rw [a,u]
  · rw [b,v]
  · rw [c,w]; unfold E P N
    rw [(h.map Block.e).sum_eq,(h.map Block.p).sum_eq,(h.map Block.n).sum_eq]
  · rw [three,three]
    exact (h.map _).sum_eq

def separated : List Block → Prop
  | [] => True
  | a :: l => a.p*a.n = 0 ∧ separated l

def plusFirst : List Block → Prop
  | [] => True
  | a :: l => (a.n = 0 ∨ P l = 0) ∧ plusFirst l

def minusFirst : List Block → Prop
  | [] => True
  | a :: l => (a.p = 0 ∨ N l = 0) ∧ minusFirst l

theorem extremal (l : List Block) (hs : separated l) :
    (signed l = P l*N l ↔ plusFirst l) ∧
    (signed l = -(P l*N l) ↔ minusFirst l) := by
  induction l with
  | nil => simp [signed,P,N,plusFirst,minusFirst]
  | cons a l ih =>
    rw [separated] at hs
    obtain ⟨h1,h2⟩ := ih hs.2
    obtain ⟨_,_,_,hp,hn⟩ := data l
    obtain ⟨lo,hi⟩ := abs_le.mp (bound l)
    rw [signed,plusFirst,minusFirst,show P (a::l) = a.p+P l from rfl,
      show N (a::l) = a.n+N l from rfl,← h1,← h2,← mul_eq_zero,← mul_eq_zero]
    have hpn := hs.1
    constructor
    · constructor
      · intro he
        constructor <;> linarith only [hi,he,hpn,mul_nonneg a.hn hp]
      · rintro ⟨hn',he⟩
        linarith only [hn',he,hpn]
    · constructor
      · intro he
        constructor <;> linarith only [lo,he,hpn,mul_nonneg a.hp hn]
      · rintro ⟨hp',he⟩
        linarith only [hp',he,hpn]

theorem sharp (l : List Block) (hs : separated l) :
    |((prod l).coeff 4 - (prod l.reverse).coeff 4).imI| = 4*√3*P l*N l ↔
      plusFirst l ∨ minusFirst l := by
  obtain ⟨h1,h2⟩ := extremal l hs
  rw [reverse]
  change |4*√3*signed l| = _ ↔ _
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*√3 by positivity),mul_assoc (4*√3),
    mul_right_inj' (by positivity : (4:ℝ)*√3 ≠ 0),← h1,← h2]
  have hnn := mul_nonneg (data l).2.2.2.1 (data l).2.2.2.2
  constructor
  · intro he
    rcases le_total 0 (signed l) with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans he)
    · exact Or.inr (by rw [abs_of_nonpos h] at he; linarith)
  · rintro (h|h) <;> simp [h,abs_of_nonneg hnn]

theorem tile_separated {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (t : ℝ) :
    separated (OrbWeights30.blocks s w z t) := by
  unfold OrbWeights30.blocks
  induction s.toList with
  | nil => trivial
  | cons i l ih =>
    rw [List.map_cons,separated]
    refine ⟨?_,ih⟩
    simp only [tile]
    rcases le_total 0 (√(w i)*(z i-t)) with h|h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h]

#print axioms tile_separated
#print axioms perm
#print axioms sharp
end OrbReverse30

namespace OrbWeights30
variable {ι : Type*} (w z : ι → ℝ)
def V (s : Finset ι) := loss s w z (fit s w z)
def h (a b : Finset ι) := mass a w * mass b w / (mass a w + mass b w)
def E (a b : Finset ι) := h w a b * (fit a w z - fit b w z)^2
def J (a b : Finset ι) := h w a b * |K w z a b|

theorem linear_fit (s : Finset ι) (hs : 0 < mass s w) (t : ℝ) :
    loss s w z t = V w z s + mass s w * (t-fit s w z)^2 := by
  have ident (b : ℝ) : loss s w z b = (∑ i ∈ s, w i*z i^2)
      - 2*b*(∑ i ∈ s, w i*z i) + mass s w*b^2 := by
    unfold mass loss
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  unfold V
  rw [ident,ident]
  unfold fit
  field_simp
  ring

theorem merge [DecidableEq ι] (a b : Finset ι) (ha : 0 < mass a w) (hb : 0 < mass b w)
    (hd : Disjoint a b) :
    V w z (a ∪ b) = V w z a + V w z b + E w z a b := by
  have eq : fit (a ∪ b) w z = (mass a w*fit a w z+mass b w*fit b w z)/(mass a w+mass b w) := by
    unfold fit
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
    unfold mass
    rw [sum_union hd,sum_union hd]
  have cost (t) : loss (a ∪ b) w z t = loss a w z t + loss b w z t := sum_union hd
  change loss (a ∪ b) w z (fit (a ∪ b) w z) = _
  rw [cost,linear_fit w z a ha,linear_fit w z b hb,eq]
  unfold E h
  field_simp
  ring

theorem link (a b : Finset ι) (hw : ∀ i, 0 ≤ w i) (ha : 0 < mass a w) (hb : 0 < mass b w) :
    0 ≤ E w z a b ∧ E w z a b ≤ J w z a b ∧
    J w z a b ^ 2 ≤ E w z a b * (2*(V w z a + V w z b)+E w z a b) := by
  let t := (fit a w z+fit b w z)/2
  let d := fit a w z-fit b w z
  have hh : 0 < h w a b := by unfold h; positivity
  have he : 0 ≤ E w z a b := mul_nonneg hh.le (sq_nonneg _)
  refine ⟨he,mul_le_mul_of_nonneg_left (kj w z a b hw ha hb) hh.le,?_⟩
  have vr (s : Finset ι) (hs : 0 < mass s w) (ht : (t-fit s w z)^2 = d^2/4) :
      rho s w z t ^ 2 ≤ V w z s / mass s w + d^2/4 := by
    have aux := square_lower s w z (fun i _ => hw i) hs t
    rw [linear_fit w z s hs,ht] at aux
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add,mul_div_cancel₀ _ hs.ne']
    exact aux
  have va := vr a ha (by unfold t d; ring)
  have vb := vr b hb (by unfold t d; ring)
  have sum : (rho a w z t + rho b w z t)^2 ≤ 2*(V w z a/mass a w + V w z b/mass b w)+d^2 := by
    linarith only [va,vb,sq_nonneg (rho a w z t-rho b w z t)]
  have vp (s : Finset ι) : 0 ≤ V w z s := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have cmp : h w a b * (V w z a/mass a w+V w z b/mass b w) ≤ V w z a + V w z b := by
    unfold h
    field_simp
    linarith only [mul_nonneg ha.le (vp a),mul_nonneg hb.le (vp b)]
  have charge : h w a b*(rho a w z t+rho b w z t)^2 ≤ 2*(V w z a+V w z b)+E w z a b := by
    change _ ≤ _ + h w a b*d^2
    linarith only [cmp,mul_le_mul_of_nonneg_left sum hh.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left charge he)
  unfold J E K
  rw [mul_pow,sq_abs,mul_pow]
  unfold t
  exact le_of_eq (by ring)

#print axioms merge
#print axioms link
end OrbWeights30

namespace OrbTree30
-- Each interior split records its between-group variance e, its charge j
-- and the child subtrees. Leaves have both costs zero.
inductive Split
  | leaf
  | node (a b : Split) (e j : ℝ)
open Split

def variance : Split → ℝ
  | leaf => 0
  | node a b e _ => variance a + variance b + e
def total : Split → ℝ
  | leaf => 0
  | node a b _ j => total a + total b + j
def valid : ℕ → Split → Prop
  | _,leaf => True
  | 0,node _ _ _ _ => False
  | n+1,node a b e j =>
    valid n a ∧ valid n b ∧ 0 ≤ e ∧ e ≤ j ∧
    j^2 ≤ e*(2*(variance a+variance b)+e)

theorem nonneg {n : ℕ} {s : Split} (hv : valid n s) : 0 ≤ variance s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | leaf => exact le_rfl
    | node => exact False.elim hv
  | succ n ih =>
    cases s with
    | leaf => exact le_rfl
    | node a b e j =>
      exact add_nonneg (add_nonneg (ih hv.1) (ih hv.2.1)) hv.2.2.1

theorem combine {v t j e c : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    (ht : t ≤ c*v) (hc : 0 ≤ c) (hn : 0 ≤ t) (hj : 0 ≤ j)
    (hl : j^2 ≤ e*(2*v+e)) :
    (t+j)^2 ≤ (c^2+2)*(v+e)^2 := by
  have bound : 2*c*j ≤ c^2*e+(2*v+e) := by
    rcases he.eq_or_lt with h|h
    · subst e; nlinarith
    apply le_of_mul_le_mul_left _ h
    linarith only [hl,sq_nonneg (c*e-j)]
  apply (pow_le_pow_left₀ (add_nonneg hn hj) (add_le_add ht le_rfl) 2).trans
  linarith only [mul_le_mul_of_nonneg_left bound hv,hl,
    mul_nonneg (mul_nonneg (sq_nonneg c) he) (add_nonneg hv he),
    mul_nonneg he (add_nonneg hv he)]

theorem tree (n : ℕ) (s : Split) (hv : valid (n+1) s) :
    variance s ≤ total s ∧ total s ≤ √(2*(n:ℝ)+1)*variance s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | leaf => simp [variance,total]
    | node a b e j =>
      obtain ⟨ha,hb,he,hej,hj⟩ := hv
      cases a <;> cases b <;> simp only [valid,variance,total] at *
      all_goals try contradiction
      norm_num at *
      constructor
      · exact hej
      · nlinarith
  | succ n ih =>
    cases s with
    | leaf => simp [variance,total]
    | node a b e j =>
      obtain ⟨ha,hb,he,hej,hj⟩ := hv
      obtain ⟨la,ua⟩ := ih a ha
      obtain ⟨lb,ub⟩ := ih b hb
      have hn := add_nonneg (nonneg ha) (nonneg hb)
      have hl := add_le_add la lb
      have ht := add_le_add ua ub
      rw [← mul_add] at ht
      rw [variance,total]
      refine ⟨add_le_add hl hej,?_⟩
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hn he))
      have hu := combine hn he ht (Real.sqrt_nonneg _) (hn.trans hl) (he.trans hej) hj
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [Real.sq_sqrt (by positivity)] at hu
      push_cast
      linarith only [hu]
#print axioms tree

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)

inductive Built : ℕ → Finset ι → Split → Prop
  | tip (n : ℕ) (i : ι) : Built n {i} leaf
  | join {n : ℕ} {a b : Finset ι} {l r : Split} (hd : Disjoint a b)
      (left : Built n a l) (right : Built n b r) :
      Built (n+1) (a ∪ b) (node l r (OrbWeights30.E w z a b) (OrbWeights30.J w z a b))

open OrbWeights30
theorem realize (hw : ∀ i, 0 < w i) {n : ℕ} {u : Finset ι} {s : Split}
    (hs : Built w z n u s) :
    0 < mass u w ∧ variance s = V w z u ∧ valid n s := by
  induction hs with
  | tip n i =>
    have hfit : fit {i} w z = z i := by simp [fit,mass,(hw i).ne']
    refine ⟨by simpa [mass] using hw i,?_,?_⟩
    · simp [variance,V,hfit,loss]
    · cases n <;> trivial
  | @join n a b l r hd left right ihl ihr =>
    obtain ⟨ha,ela,hla⟩ := ihl
    obtain ⟨hb,erb,hrb⟩ := ihr
    have hm : mass (a ∪ b) w = mass a w + mass b w := sum_union hd
    refine ⟨by rw [hm]; exact add_pos ha hb,?_,?_⟩
    · rw [variance,ela,erb,merge w z a b ha hb hd]
    · rw [valid,ela,erb]
      exact ⟨hla,hrb,link w z a b (fun i => (hw i).le) ha hb⟩

theorem rows_tree (hw : ∀ i, 0 < w i) (n : ℕ) {u : Finset ι} {s : Split}
    (hs : Built w z (n+1) u s) :
    V w z u ≤ total s ∧ total s ≤ √(2*(n:ℝ)+1)*V w z u := by
  obtain ⟨_,he,hv⟩ := realize w z hw hs
  rw [← he]
  exact tree n s hv
#print axioms rows_tree

end OrbTree30

