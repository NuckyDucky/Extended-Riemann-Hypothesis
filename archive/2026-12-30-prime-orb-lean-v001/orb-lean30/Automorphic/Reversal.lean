import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! §48. Work directly in the finite dyadic kernel, with real polynomials.
No Fourier or probability representation is assumed. -/
noncomputable section
namespace OrbReversal
open Polynomial
abbrev Poly := Polynomial ℝ
def pair (p r : Poly) : ℝ :=
  p.sum fun i a => r.sum fun j b => a*b*(1/2 : ℝ)^(i-j+(j-i))
def E (p : Poly) := pair p p

theorem plus (p r s : Poly) : pair (p+r) s = pair p s + pair r s := by
  unfold pair
  rw [Polynomial.sum_add_index _ _ _ (by intro i; simp [Polynomial.sum_def])
    (by intro i x y; simp [Polynomial.sum_def, add_mul, Finset.sum_add_distrib])]


theorem sym (p r : Poly) : pair p r = pair r p := by
  simp only [pair,Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (p.coeff i),add_comm (i-j)]

theorem plusR (p r s : Poly) : pair p (r+s) = pair p r + pair p s := by
  rw [sym, plus, sym r, sym s]

theorem mono (i j : ℕ) (a b : ℝ) :
    pair (monomial i a) (monomial j b) = a*b*(1/2 : ℝ)^(i-j+(j-i)) := by
  unfold pair
  rw [sum_monomial_index _ _ (by simp [Polynomial.sum_def]), sum_monomial_index _ _ (by simp)]

theorem scale (a : ℝ) (p r : Poly) : pair (C a * p) r = a * pair p r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, plus, hp, hq, plus, mul_add]
  | monomial i b =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [plusR, hp, hq, plusR, mul_add]
    | monomial j c => rw [mul_comm (C a), monomial_mul_C,mono,mono]; ring

theorem minus (p r s : Poly) : pair (p-r) s = pair p s - pair r s := by
  rw [show p-r = p + C (-1 : ℝ)*r by simp [sub_eq_add_neg],plus,scale]
  ring

theorem offset (p r : Poly) (n : ℕ) :
    pair (X^n*p) (X^n*r) = pair p r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,plus,hp,hq,plus]
  | monomial i a =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add,plusR,hp,hq,plusR]
    | monomial j b =>
      rw [← monomial_one_right_eq_X_pow, monomial_mul_monomial,
          monomial_mul_monomial,mono,mono]
      simp; omega

theorem cross (p r : Poly) (n : ℕ) (hp : p.natDegree ≤ n) :
    pair p (X^n*r) = p.eval 2 * (1/2 : ℝ)^n * r.eval (1/2) := by
  revert p
  apply Polynomial.induction_with_natDegree_le (fun p =>
    pair p (X^n*r) = p.eval 2 * (1/2 : ℝ)^n * r.eval (1/2)) n
  · simp [pair]
  · intro i a _ hi
    rw [C_mul_X_pow_eq_monomial]
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add,plusR,hp,hq,eval_add,mul_add]
    | monomial j b =>
      rw [eval_monomial,eval_monomial,← monomial_one_right_eq_X_pow,
        monomial_mul_monomial,mono,show i-(n+j)+(n+j-i) = n-i+j by omega,pow_add]
      have hh : (1/2 : ℝ)^(n-i) = 2^i*(1/2 : ℝ)^n := by
        conv => rhs; arg 2; rw [← Nat.add_sub_of_le hi, pow_add]
        rw [← mul_assoc, ← mul_pow]
        norm_num
      rw [hh]
      ring
  · intro p q _ _ hp hq
    rw [plus,hp,hq,eval_add]
    ring

theorem quad (p q : Poly) :
    E (p+q) = E p + E q + 2 * pair p q ∧
    E (p-q) = E p + E q - 2 * pair p q := by
  unfold E
  constructor
  · rw [plus,plusR,plusR,sym q p]; ring
  · rw [minus,sym p (p-q),sym q (p-q),minus,minus,sym q p]; ring

theorem cons (a : ℝ) (p : Poly) :
    E (C a + X*p) = a^2 + a*p.eval (1/2) + E p := by
  have h := cross (C a) p 1 (by simp)
  have g := offset p p 1
  rw [pow_one,eval_C] at h
  rw [pow_one] at g
  rw [(quad _ _).1,h]
  unfold E
  rw [g,← monomial_zero_left,mono]
  norm_num
  ring

def slack (p : Poly) := 3*E p - 3/2*(p.eval (1/2))^2

theorem step (a : ℝ) (p : Poly) :
    a^2 + slack p ≤ slack (C a + X*p) := by
  simp only [slack,cons,eval_add,eval_C,eval_mul,eval_X]
  nlinarith [sq_nonneg (a + 3/2*p.eval (1/2))]

theorem sharp_aux (N : ℕ) (p : Poly) (h : p.natDegree ≤ N) :
    (p.eval (-1))^2 ≤ ((N:ℝ)+1)*slack p := by
  induction N generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
    generalize p.coeff 0 = a
    simp only [slack,E,← monomial_zero_left,mono]
    norm_num
    nlinarith [sq_nonneg a]
  | succ n ih =>
    have bound := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have hstep := step (p.coeff 0) p.divX
    rw [add_comm (C _),X_mul_divX_add] at hstep
    have ev := congrArg (fun q : Poly => q.eval (-1)) (X_mul_divX_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C] at ev
    push_cast
    rw [← ev]
    have hn : (0:ℝ) < n+1 := by positivity
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [mul_le_mul_of_nonneg_left hstep (show 0 ≤ ((n:ℝ)+1)*((n:ℝ)+1+1) by positivity),
      mul_le_mul_of_nonneg_left bound (show 0 ≤ (n:ℝ)+1+1 by positivity),
      sq_nonneg (((n:ℝ)+1)*p.coeff 0 + p.divX.eval (-1))]

theorem nonneg (p : Poly) : 0 ≤ E p := by
  have h := sharp_aux p.natDegree p le_rfl
  have hs := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) h)
    (show (0:ℝ) < p.natDegree + 1 by positivity)
  unfold slack at hs
  nlinarith [sq_nonneg (p.eval (1/2))]

#print axioms cross
#print axioms sharp_aux
#print axioms nonneg



def B (n : ℕ) : Poly := ∑ i ∈ Finset.range n, (-X)^i

theorem bnext (n : ℕ) : B (n+1) = 1 + (-X)*B n := by
  unfold B
  rw [Finset.mul_sum,Finset.sum_range_succ']
  simp only [pow_succ',pow_zero,add_comm]

theorem offNeg (p r : Poly) : pair (-X*p) (-X*r) = pair p r := by
  have h := offset p r 1
  rw [pow_one] at h
  rw [show -X*p = C (-1 : ℝ)*(X*p) by simp,
      show -X*r = C (-1 : ℝ)*(X*r) by simp,scale,sym,scale,sym (X*r),h]
  ring

theorem offNegPow (p r : Poly) (n : ℕ) :
    pair ((-X)^n*p) ((-X)^n*r) = pair p r := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,mul_assoc (-X),offNeg,ih]

theorem adjoint (p r : Poly) (n : ℕ) :
    pair (B (n+1)*p) ((-X)^n*r) = pair p (B (n+1)*r) := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [bnext (n+1),add_mul,one_mul,mul_assoc,plus,pow_succ',mul_assoc (-X) ((-X)^n),
        offNeg,ih]
    have e : 1 + (-X)*B (n+1) = B (n+1) + (-X)^(n+1) := by
      rw [← bnext]; exact Finset.sum_range_succ _ _
    rw [e,add_mul,plusR,pow_succ',mul_assoc (-X) ((-X)^n),add_comm]

theorem growth (n s : ℕ) (d : ℝ)
    (h : d * E (B (n+1)^s) ≤ E (B (n+1)^(s+1))) (hd : 0 ≤ d) :
    d * E (B (n+1)^(s+1)) ≤ E (B (n+1)^(s+2)) := by
  let p := B (n+1)^s
  let r := B (n+1)*p
  let q := B (n+1)*r
  let v := (-X)^n*p
  have hz := nonneg (q - C d*v)
  rw [(quad _ _).2, sym q,scale] at hz
  have ev : E (C d*v) = d^2 * E p := by
    unfold E v
    rw [scale,sym,scale,offNegPow]; ring
  have ec : pair v q = E r := by
    rw [sym]; exact adjoint r p n
  rw [ev,ec] at hz
  rw [show s+2 = (s+1)+1 by rfl,pow_succ' _ (s+1),pow_succ' _ s]
  rw [pow_succ'] at h
  change d * E p ≤ E r at h
  change d * E r ≤ E q
  nlinarith [mul_le_mul_of_nonneg_left h hd]

theorem bVal (n : ℕ) :
    0 ≤ (B n).eval (1/2) ∧ (B n).eval (1/2) ≤ 1 ∧ (B n).eval (-1) = n ∧
    E (B n) = (n:ℝ)/3 + (2/3)*(B n).eval (1/2) := by
  induction n with
  | zero => simp [B,E,pair]
  | succ n ih =>
    obtain ⟨l,u,v,e⟩ := ih
    have ec := cons 1 (-B n)
    have en : E (-B n) = E (B n) := by
      unfold E
      rw [show -B n = C (-1:ℝ)*B n by simp,scale,sym,scale]
      ring
    rw [en,e,eval_neg,map_one,mul_neg,← neg_mul] at ec
    rw [bnext,ec]
    simp only [eval_add,eval_one,eval_mul,eval_neg,eval_X,v,Nat.cast_succ]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> ring

theorem bSquare (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^3 ≤ 6 * E (B n ^ 2) := by
  have hdeg : (B n).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hl := Finset.mem_range.mp hi
    refine natDegree_pow_le.trans ?_
    rw [natDegree_neg, natDegree_X, mul_one]
    omega
  have e := sharp_aux (2*n-1) (B n ^ 2)
    (le_trans (natDegree_pow_le) (by omega))
  rw [eval_pow,(bVal n).2.2.1,slack,Nat.cast_sub (by omega),Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] at e
  have h : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ h
  nlinarith only [e, mul_nonneg h.le (sq_nonneg ((B n ^ 2).eval (1/2)))]

#print axioms bSquare
#print axioms growth

def rs : ℕ → Poly × Poly
  | 0 => (1,1)
  | n+1 => ((rs n).1 + X^(2^n)*(rs n).2,(rs n).1 - X^(2^n)*(rs n).2)
def P (n : ℕ) := (rs n).1
def Q (n : ℕ) := (rs n).2
theorem pn (n : ℕ) : P (n+1) = P n + X^(2^n)*Q n := rfl
theorem qn (n : ℕ) : Q (n+1) = P n - X^(2^n)*Q n := rfl
theorem e1 : E 1 = 1 := by
  have h := cons 1 0
  simpa [show E 0 = 0 by simp [E,pair]] using h

theorem complement (n : ℕ) (p : Poly) :
    E (P n * p) + E (Q n * p) = 2*(2:ℝ)^n*E p := by
  induction n with
  | zero => simp [P,Q,rs]; ring
  | succ n ih =>
    rw [pn,qn,add_mul,sub_mul,mul_assoc (X^_), (quad _ _).1,(quad _ _).2,
      show E (X^(2^n)*(Q n*p)) = E (Q n*p) from offset _ _ _,pow_succ]
    linarith

theorem normSum (n : ℕ) : E (P n) + E (Q n) = 2*(2:ℝ)^n := by
  simpa [e1] using complement n 1

theorem deg (n : ℕ) : (P n).natDegree < 2^n ∧ (Q n).natDegree < 2^n := by
  induction n with
  | zero => simp [P,Q,rs]
  | succ n ih =>
    have h := natDegree_mul_le (p := (X:Poly)^(2^n)) (q := Q n)
    rw [natDegree_X_pow] at h
    rw [pn,qn,pow_succ]
    exact ⟨lt_of_le_of_lt (natDegree_add_le _ _) (by omega),
      lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)⟩


theorem evalAtTwo (n : ℕ) :
    |(P n).eval 2| ≤ 2^(2^n)-1 ∧ |(Q n).eval 2| ≤ 2^(2^n)-1 ∧
    1 ≤ (-1:ℝ)^n*(Q n).eval 2 ∧
    1 ≤ (-1:ℝ)^n*(P (n+1)).eval 2 := by
  have base (k : ℕ) :
      |(P k).eval 2| ≤ 2^(2^k)-1 ∧ |(Q k).eval 2| ≤ 2^(2^k)-1 ∧
      1 ≤ (-1:ℝ)^k*(Q k).eval 2 := by
    induction k with
    | zero => norm_num [P,Q,rs]
    | succ k ih =>
      obtain ⟨a,b,c⟩ := ih
      have h0 : (0:ℝ) ≤ 2^(2^k) := by positivity
      rw [pn,qn,pow_succ 2 k,pow_mul,pow_succ (-1:ℝ)]
      simp only [eval_add,eval_sub,eval_mul,eval_X_pow]
      have ha : |(-1:ℝ)^k*(P k).eval 2| ≤ 2^(2^k)-1 := by simpa [abs_mul] using a
      have hx := mul_le_mul_of_nonneg_left b h0
      have hy := mul_le_mul_of_nonneg_left c h0
      constructor
      · refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul,abs_of_nonneg h0]
        linarith
      constructor
      · refine le_trans (abs_sub _ _) ?_
        rw [abs_mul,abs_of_nonneg h0]
        linarith
      · linarith [(abs_le.mp ha).2]
  have h := base n
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  rw [pn,eval_add,eval_mul,eval_X_pow]
  have ha : |(-1:ℝ)^n*(P n).eval 2| ≤ 2^(2^n)-1 := by simpa [abs_mul] using h.1
  linarith [(abs_le.mp ha).1,mul_le_mul_of_nonneg_left h.2.2 (show (0:ℝ) ≤ 2^(2^n) by positivity)]

theorem evalAtHalf (n : ℕ) :
    |(P n).eval (1/2)-1| ≤ 1-2*(1/2:ℝ)^(2^n) ∧
    |(Q n).eval (1/2)-1| ≤ 1-2*(1/2:ℝ)^(2^n) := by
  induction n with
  | zero => norm_num [P,Q,rs]
  | succ k ih =>
    rw [pn,qn,pow_succ 2 k,pow_mul]
    simp only [eval_add,eval_sub,eval_mul,eval_X_pow]
    obtain ⟨a,b⟩ := abs_le.mp ih.1
    obtain ⟨c,d⟩ := abs_le.mp ih.2
    have h0 : (0:ℝ) ≤ (1/2:ℝ)^(2^k) := by positivity
    rw [abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_left c h0,
      mul_le_mul_of_nonneg_left d h0]


set_option maxHeartbeats 2000000 in
theorem eight : E (Q 3 ^ 2) < E (B 8 ^ 2) := by
  have a : Q 3 ^ 2 = (C (1:ℝ) + X*(C (2:ℝ) + X*(C (3:ℝ) + X*(C (0:ℝ) + X*(C (-3:ℝ) + X*(C (-6:ℝ) + X*(C (-1:ℝ) + X*(C (0:ℝ) + X*(C (3:ℝ) + X*(C (-2:ℝ) + X*(C (1:ℝ) + X*(C (0:ℝ) + X*(C (3:ℝ) + X*(C (-2:ℝ) + X*(C (1:ℝ) + X*0))))))))))))))) := by
    norm_num [Q,rs,map_ofNat]
    ring
  have b : B 8 ^ 2 = (C (1:ℝ) + X*(C (-2:ℝ) + X*(C (3:ℝ) + X*(C (-4:ℝ) + X*(C (5:ℝ) + X*(C (-6:ℝ) + X*(C (7:ℝ) + X*(C (-8:ℝ) + X*(C (7:ℝ) + X*(C (-6:ℝ) + X*(C (5:ℝ) + X*(C (-4:ℝ) + X*(C (3:ℝ) + X*(C (-2:ℝ) + X*(C (1:ℝ) + X*0))))))))))))))) := by
    norm_num [B, Finset.sum_range_succ,map_ofNat]
    ring
  rw [a,b]
  have hz : E 0 = 0 := by simp [E,pair]
  norm_num only [cons,eval_add,eval_C,eval_mul,eval_X,eval_zero,hz]

#print axioms complement
#print axioms evalAtTwo
#print axioms evalAtHalf
#print axioms eight


theorem rs_pair (n : ℕ) :
    |pair (P n) (X^(2^n)*Q n)| ≤ 2 := by
  rw [cross _ _ _ (deg n).1.le,abs_mul,abs_mul,
      abs_of_nonneg (show 0 ≤ (1/2:ℝ)^(2^n) by positivity)]
  have v := (evalAtTwo n).1
  have t := (evalAtHalf n).2
  have u : |(Q n).eval (1/2)| ≤ 2 := by
    rw [abs_le] at t ⊢
    have h0 : (0:ℝ) ≤ (1/2:ℝ)^(2^n) := by positivity
    constructor <;> linarith
  have y : |(P n).eval 2| *(1/2:ℝ)^(2^n) ≤ 1 := by
    calc
      _ ≤ (2:ℝ)^(2^n)*(1/2:ℝ)^(2^n) := by gcongr; linarith
      _ = 1 := by rw [← mul_pow]; norm_num
  simpa using mul_le_mul y u (abs_nonneg _) (by norm_num)

theorem scores (n : ℕ) :
    E (P (n+1)) = (2:ℝ)^(n+1) + 2*pair (P n) (X^(2^n)*Q n) ∧
    E (Q (n+1)) = (2:ℝ)^(n+1) - 2*pair (P n) (X^(2^n)*Q n) := by
  rw [pn,qn,(quad _ _).1,(quad _ _).2,show E (X^(2^n)*Q n) = E (Q n) from offset _ _ _,
      normSum,pow_succ']; exact ⟨rfl,rfl⟩

theorem odd_choice (k : ℕ) :
    E (P (2*k+3)) < E (Q (2*k+3)) ∧ (Q (2*k+3)).eval 1 = 0 := by
  constructor
  · let n := 2*k+2
    have a := (evalAtTwo (2*k+1)).2.2.2
    rw [pow_succ,pow_mul] at a
    norm_num at a
    have ha : (P n).eval 2 < 0 := by unfold n; linarith
    have v := (abs_le.mp (evalAtHalf n).2).1
    have h0 : (0:ℝ) < (1/2:ℝ)^(2^n) := by positivity
    have hb : 0 < (Q n).eval (1/2) := by linarith
    have neg : pair (P n) (X^(2^n)*Q n) < 0 := by
      rw [cross _ _ _ (deg n).1.le]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha h0) hb
    change E (P (n+1)) < E (Q (n+1))
    rw [(scores n).1,(scores n).2]
    linarith
  · have ev (j : ℕ) : (Q (2*j+1)).eval 1 = 0 := by
      induction j with
      | zero => norm_num [Q,rs]
      | succ j ih =>
        rw [show 2*(j+1)+1=2*j+1+1+1 by omega,qn,pn (2*j+1),qn (2*j+1)]
        simp [ih]
    simpa only [show 2*(k+1)+1=2*k+3 by omega] using ev (k+1)

def Chosen (n : ℕ) (a : Poly) :=
  (a=P n ∧ E (Q n) ≤ E a) ∨ (a=Q n ∧ E (P n) ≤ E a)

theorem initial {n : ℕ} {a : Poly} (h : Chosen n a) :
    (2:ℝ)^n ≤ E a ∧ E a ≤ (2:ℝ)^n+4 := by
  have total := normSum n
  cases n with
  | zero =>
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [show P 0 = 1 by rfl,show Q 0 = 1 by rfl,e1]
  | succ n =>
    obtain ⟨l,u⟩ := abs_le.mp (rs_pair n)
    obtain ⟨p,q⟩ := scores n
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> constructor <;> linarith

theorem bound_step {n : ℕ} {a : Poly} (h : Chosen n a) (s : ℕ) :
    E (a^(s+1)) ≤ 2*(2:ℝ)^n*E (a^s) := by
  rw [pow_succ',← complement n]
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact le_add_of_nonneg_right (nonneg _)
  · exact le_add_of_nonneg_left (nonneg _)

theorem alternating_growth (N : ℕ) (hN : 8 ≤ N) (s : ℕ) (hs : 1 ≤ s) :
    2*(N:ℝ)*E (B N ^ s) ≤ E (B N ^ (s+1)) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [pow_one,(bVal N).2.2.2]
    have h := bSquare N (by omega)
    have h8 : (8:ℝ) ≤ N := by exact_mod_cast hN
    have t : (N:ℝ)^2 ≥ 4*N+8 := by nlinarith
    nlinarith only [h, mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ N by positivity),
      mul_le_mul_of_nonneg_left (bVal N).2.1 (show (0:ℝ) ≤ N by positivity)]
  | succ s hs ih =>
    cases N with
    | zero => omega
    | succ n => exact growth n s _ ih (by positivity)

theorem compare_sq {n : ℕ} {a : Poly} (hn : 3 ≤ n) (h : Chosen n a) :
    E (a^2) < E (B (2^n)^2) := by
  rcases eq_or_lt_of_le hn with he|hl
  · subst n
    have q : E (P 3) < E (Q 3) := (odd_choice 0).1
    rcases h with ⟨rfl,c⟩|⟨rfl,_⟩
    · linarith
    · exact eight
  have h16 : (16:ℝ) ≤ 2^n := by
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ 2^n := by gcongr; norm_num; omega
  have t : 12*((2:ℝ)^n+4) < ((2:ℝ)^n)^2 := by nlinarith
  have t' := mul_lt_mul_of_pos_left t (show (0:ℝ) < 2^n by positivity)
  have hs := bSquare (2^n) (by positivity)
  push_cast at hs
  have hu := bound_step h 1
  rw [pow_one] at hu
  nlinarith only [hs,t',hu,mul_le_mul_of_nonneg_left (initial h).2
    (show (0:ℝ) ≤ 2^n by positivity)]

/-- The full strict reversal, simultaneous in all self-convolution powers. -/
theorem persistent {n : ℕ} {a : Poly} (hn : 3 ≤ n) (h : Chosen n a) :
    E (B (2^n)) < E a ∧ ∀ s : ℕ, 2 ≤ s → E (a^s) < E (B (2^n)^s) := by
  have h8 : 8 ≤ 2^n := by
    calc
      8 = 2^3 := rfl
      _ ≤ 2^n := by gcongr
  constructor
  · rw [(bVal _).2.2.2]
    have ht : (8:ℝ) ≤ ↑(2^n : ℕ) := by exact_mod_cast h8
    push_cast at ht ⊢
    linarith [(initial h).1,(bVal (2^n)).2.1]
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact compare_sq hn h
  | succ s hs ih =>
    have hb := alternating_growth (2^n) h8 s (by omega)
    push_cast at hb
    exact lt_of_le_of_lt (bound_step h s)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_left ih (by positivity)) hb)

theorem odd_persistent (k : ℕ) :
    let n := 2*k+3
    (Q n).eval 1 = 0 ∧ E (B (2^n)) < E (Q n) ∧
      ∀ s : ℕ, 2 ≤ s → E (Q n ^ s) < E (B (2^n)^s) :=
  ⟨(odd_choice k).2,persistent (by omega) (Or.inr ⟨rfl,(odd_choice k).1.le⟩)⟩

#print axioms persistent
#print axioms odd_persistent


theorem signs (n i : ℕ) (hi : i < 2^n) :
    |(P n).coeff i| = 1 ∧ |(Q n).coeff i| = 1 := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by omega
    simp [this,P,Q,rs]
  | succ n ih =>
    rw [pn,qn,coeff_add,coeff_sub,coeff_X_pow_mul']
    split
    · rename_i h
      rw [coeff_eq_zero_of_natDegree_lt ((deg n).1.trans_le h)]
      rw [pow_succ] at hi
      simpa using (ih (i-2^n) (by omega)).2
    · rename_i h
      simpa using (ih i (by omega)).1

theorem bSigns (n i : ℕ) (hi : i < n) : |(B n).coeff i| = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [bnext,neg_mul,← sub_eq_add_neg,coeff_sub]
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_eq_zero_of_natDegree_lt (by simp : (1:Poly).natDegree < i+1),
        coeff_X_mul,zero_sub,abs_neg]
      exact ih i (by omega)

open Finset
def tally (p : Poly) (N : ℕ) (v : ℝ) := ((range N).filter (fun i => p.coeff i = v)).card

theorem count_half {p : Poly} {N : ℕ} (hp : p.natDegree < N)
    (hz : p.eval 1 = 0) (hs : ∀ i < N, |p.coeff i| = 1)
    {v : ℝ} (hv : |v| = 1) : 2*tally p N v = N := by
  have e : ∑ i ∈ range N, p.coeff i = 0 := by
    simpa using (eval_eq_sum_range' hp (1:ℝ)).symm.trans hz
  have aux : ∑ i ∈ range N, (if p.coeff i = v then (1:ℝ) else 0) =
      ∑ i ∈ range N, (1+v*p.coeff i)/2 := by
    refine sum_congr rfl fun i hi => ?_
    have h := hs i (mem_range.mp hi)
    rcases abs_eq_abs.mp (h.trans hv.symm) with h1|h1
    · rw [h1,ite_eq_left rfl,←sq,←sq_abs,hv]
      norm_num
    · have hv0 : v ≠ 0 := by intro t; simp [t] at hv
      rw [ite_eq_right (by intro t; apply hv0; linarith),h1,mul_neg,←sq,←sq_abs,hv]
      norm_num
  rw [sum_boole,←sum_div,sum_add_distrib,←mul_sum,e] at aux
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,mul_zero,add_zero] at aux
  unfold tally
  exact_mod_cast (show (2:ℝ)*↑(#{i ∈ range N | p.coeff i = v}) = N by linarith)

theorem equal_counts (k : ℕ) (v : ℝ) (hv : |v| = 1) :
    let n := 2*k+3
    tally (Q n) (2^n) v = tally (B (2^n)) (2^n) v := by
  intro n
  have h₁ := count_half (deg n).2 (odd_choice k).2 (fun i hi => (signs n i hi).2) hv
  have hb : (B (2^n)).natDegree < 2^n := by
    have hn : 0 < 2^n := by positivity
    apply Nat.lt_of_le_of_lt _ (show 2^n-1 < 2^n by omega)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine natDegree_pow_le.trans ?_
    rw [natDegree_neg,natDegree_X,mul_one]
    have := mem_range.mp hi
    omega
  have ev (j : ℕ) : (B (j*2)).eval 1 = 0 := by
    induction j with
    | zero => simp [B]
    | succ j ih =>
      rw [Nat.succ_mul,bnext,bnext (j*2)]
      simp [ih]
  have ev' : (B (2^n)).eval 1 = 0 := by
    unfold n
    rw [pow_succ]
    apply ev
  have h₂ := count_half hb ev' (bSigns _) hv
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h₁.trans h₂.symm)

#print axioms equal_counts



theorem choice_exists (n : ℕ) : ∃ a, Chosen n a := by
  rcases le_total (E (P n)) (E (Q n)) with h|h
  · exact ⟨Q n,Or.inr ⟨rfl,h⟩⟩
  · exact ⟨P n,Or.inl ⟨rfl,h⟩⟩

#print axioms choice_exists
#print axioms signs
#print axioms bSigns
#print axioms odd_choice
#print axioms compare_sq
#print axioms alternating_growth
end OrbReversal
