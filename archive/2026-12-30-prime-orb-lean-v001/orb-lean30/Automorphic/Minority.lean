import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Poisson
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
noncomputable section
namespace OrbRows
open Polynomial Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- Abstract the four scalar invariants of the two actual letters. -/
structure Frame where
  A : Bool → M
  t : ℂ
  det : ∀ b, (A b).det = 2
  sum : (A true).trace + (A false).trace = t
  mul : (A true).trace * (A false).trace = t^2-3
  mix : ∀ b d, b ≠ d → (A b * A d).trace = -(A b).trace * (A d).trace - 2

abbrev Fn := Frame → ℂ
def a (b : Bool) (x : Frame) := (x.A b).trace
def prod (s : List Bool) (x : Frame) := (s.map x.A).prod
def tr (s : List Bool) (x : Frame) := (prod s x).trace
def lead (s : List Bool) (x : Frame) := (s.map fun b => a b x).prod
def err (s : List Bool) (x : Frame) := (tr s x - lead s x)/2

inductive S : ℕ → Fn → Prop
  | zero (n : ℕ) : S n 0
  | one : S 0 1
  | mul {n f} (b : Bool) : S n f → S (n+1) (a b*f)
  | pad {n f} : S n f → S (n+2) f
  | sub {n f g} : S n f → S n g → S n (f-g)

variable {n : ℕ} {f g : Fn}
theorem S.add (hf : S n f) (hg : S n g) : S n (f+g) := by
  simpa using hf.sub ((S.zero n).sub hg)
theorem S.neg (hf : S n f) : S n (-f) := by
  simpa using (S.zero n).sub hf

theorem mainTerm (s : List Bool) : S s.length (lead s) := by
  induction s with
  | nil => rw [show lead [] = 1 by funext x; simp [lead]]; exact S.one
  | cons b l ih =>
    rw [show lead (b::l) = a b * lead l by funext x; simp [lead]]
    exact ih.mul b

theorem full (s : List Bool) (h : s ≠ [] → S s.length (err s)) : S s.length (tr s) := by
  by_cases hn : s = []
  · subst s
    rw [show tr [] = 1+1 by ext x; norm_num [tr,prod,Matrix.trace_one]]
    exact S.one.add S.one
  rw [show tr s = lead s + err s + err s by funext x; simp only [Pi.add_apply,err]; ring]
  exact ((mainTerm s).add (h hn)).add (h hn)

theorem twice (A U : M) : (A*(A*U)).trace = A.trace * (A*U).trace - A.det*U.trace := by
  simp [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem sandwich (A B U : M) : (A*(B*(A*U))).trace =
    (A*B).trace * (A*U).trace + A.det*((B*U).trace - B.trace*U.trace) := by
  simp [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem lastTwo (A B U : M) : (A*(B*(B*U))).trace =
    B.trace * (A*(B*U)).trace - B.det*(A*U).trace := by
  simp [trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem expansion (s : List Bool) (hne : s ≠ []) : S s.length (err s) := by
  induction s using (measure (List.length (α := Bool))).wf.induction with
  | _ s recH =>
    have ih (u : List Bool) (h : u.length < s.length) : u ≠ [] → S u.length (err u) := recH u h
    have hall (l : List Bool) (h : l.length < s.length) := full l (ih l h)
    match s with
    | [] => contradiction
    | [b] =>
      rw [show err [b] = 0 by funext x; simp [err,tr,lead,prod,a]]
      exact S.zero _
    | b::d::l =>
      by_cases h : b=d
      · subst d
        rw [show err (b::b::l) = a b*err (b::l) - tr l by
          funext x
          simp only [err,tr,prod,lead,List.map_cons,List.prod_cons,Pi.sub_apply,Pi.mul_apply,a]
          rw [twice,x.det]
          ring]
        exact ((ih (b::l) (by simp) (by simp)).mul b).sub (hall l (by simp)).pad
      match l with
      | [] =>
        rw [show err [b,d] = -(lead [b,d]+1) by
          funext x
          simp only [err,tr,prod,lead,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,
            Pi.neg_apply,Pi.add_apply,Pi.one_apply,a,mul_one,x.mix b d h]
          ring]
        exact ((mainTerm [b,d]).add S.one.pad).neg
      | e::u =>
        by_cases he : e=d
        · subst e
          rw [show err (b::d::d::u) = a d * err (b::d::u) - tr (b::u) by
            funext x
            simp only [err,tr,prod,lead,List.map_cons,List.prod_cons,Pi.sub_apply,Pi.mul_apply,a]
            rw [lastTwo,x.det]
            ring]
          exact ((ih (b::d::u) (by simp) (by simp)).mul d).sub (hall (b::u) (by simp)).pad
        have eq : e=b := by cases b <;> cases d <;> cases e <;> simp_all
        subst e
        rw [show err (b::d::b::u) = -(a b*(a d*err (b::u))) - lead (b::d::b::u)
            - tr (b::u) + (tr (d::u) - a d*tr u) by
          funext x
          simp only [err,tr,prod,lead,List.map_cons,List.prod_cons,Pi.sub_apply,Pi.mul_apply,
            Pi.add_apply,Pi.neg_apply,a]
          rw [sandwich,x.mix b d h,x.det]
          ring]
        exact (((((ih (b::u) (by simp) (by simp)).mul d).mul b).neg.sub
          (mainTerm (b::d::b::u))).sub (hall (b::u) (by simp)).pad).add
            (((hall (d::u) (by simp)).sub ((hall u (by simp; omega)).mul d)).pad)
#print axioms expansion
end OrbRows

namespace OrbRows
open Polynomial
abbrev P := Polynomial ℤ
def Shape (n : ℕ) (p : P) : Prop := ∀ k, p.coeff k ≠ 0 → k ≤ n ∧ k%2 = n%2
variable {p q : P} {n : ℕ}
theorem Shape.zero (n : ℕ) : Shape n 0 := by simp [Shape]
theorem Shape.one : Shape 0 1 := by
  intro k hk
  by_cases h : k = 0
  · simp [h]
  · simp [coeff_one,h] at hk
theorem Shape.pad (h : Shape n p) : Shape (n+2) p := by
  intro k hk
  have := h k hk
  omega
theorem Shape.sub (h : Shape n p) (g : Shape n q) : Shape n (p-q) := by
  intro k hk
  by_cases h1 : p.coeff k = 0
  · exact g k (by simpa [coeff_sub,h1] using hk)
  exact h k h1
theorem Shape.add (h : Shape n p) (g : Shape n q) : Shape n (p+q) := by
  simpa using h.sub ((Shape.zero n).sub g)
theorem Shape.neg (h : Shape n p) : Shape n (-p) := by simpa using (Shape.zero n).sub h
theorem Shape.step (h : Shape n p) : Shape (n+1) (X*p) := by
  intro k hk
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [coeff_X_mul] at hk
    have := h k hk
    omega
def D : P := X^2-3
theorem Shape.quad (h : Shape n p) : Shape (n+2) (D*p) := by
  rw [show D*p=X*(X*p)-(p+p+p) by unfold D;ring]
  exact h.step.step.sub (h.add h |>.add h).pad
theorem Shape.power (h : Shape n p) (k : ℕ) : Shape (2*k+n) (D^k*p) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc,show 2*(k+1)+n=2*k+n+2 by omega]
    exact ih.quad
def luc : ℕ → P
  | 0 => 2
  | 1 => X
  | n+2 => X*luc (n+1) - D*luc n

theorem lucShape (n : ℕ) : Shape n (luc n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [luc,one_add_one_eq_two] using Shape.one.add Shape.one
  | one => simpa [luc] using Shape.one.step
  | more n h g => rw [luc]; exact g.step.sub h.quad

def val (x : Frame) : P →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) x.t
@[simp] theorem valX (x : Frame) : val x X = x.t := by simp [val]
theorem valD (x : Frame) : val x D = a true x * a false x := by
  unfold D
  rw [map_sub,map_pow,valX]
  simpa [a,map_ofNat] using x.mul.symm

theorem lucVal (x : Frame) (n : ℕ) : val x (luc n) = a true x ^n + a false x ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [luc,map_ofNat]
  | one => simp [luc,a,x.sum]
  | more n h g =>
    rw [luc,map_sub,map_mul,map_mul,h,g,valX,valD,← x.sum]
    unfold a
    ring

def symmP (i j : ℕ) := D^(min i j) * luc (i+j-2*min i j)
theorem symmShape (i j : ℕ) : Shape (i+j) (symmP i j) := by
  unfold symmP
  have h := (lucShape (i+j-2*min i j)).power (min i j)
  rwa [show 2*min i j+(i+j-2*min i j)=i+j by omega] at h

def mono (i j : ℕ) (x : Frame) := a true x ^i * a false x ^j
def swap (x : Frame) : Frame where
  A b := x.A (!b)
  t := x.t
  det _ := x.det _
  sum := by simpa [add_comm] using x.sum
  mul := by simpa [mul_comm] using x.mul
  mix b d h := x.mix _ _ (by cases b <;> cases d <;> simp_all)

theorem symmVal (i j : ℕ) (x : Frame) :
    val x (symmP i j) = mono i j x + mono i j (swap x) := by
  unfold symmP
  rw [map_mul,map_pow,valD,lucVal]
  change _ = a true x ^i * a false x ^j + a false x ^i * a true x ^j
  rcases le_total i j with h|h
  · rw [min_eq_left h,show i+j-2*i=j-i by omega,mul_pow]
    conv_rhs => rw [show j=i+(j-i) by omega,pow_add,pow_add]
    ring
  · rw [min_eq_right h,show i+j-2*j=i-j by omega,mul_pow]
    conv_rhs => rw [show i=j+(i-j) by omega,pow_add,pow_add]
    ring

theorem S.poly {f : Fn} (h : S n f) (i j : ℕ) :
    ∃ p, Shape (n+i+j) p ∧ ∀ x, val x p =
      mono i j x * f x + mono i j (swap x) * f (swap x) := by
  induction h generalizing i j with
  | zero n => exact ⟨0,Shape.zero _,by simp⟩
  | one => exact ⟨symmP i j, by simpa using symmShape i j, by simp [symmVal]⟩
  | @pad n f _ ih =>
    obtain ⟨p,hp,he⟩ := ih i j
    exact ⟨p,by rw [show n+2+i+j=n+i+j+2 by omega]; exact hp.pad,he⟩
  | sub _ _ ih ig =>
    obtain ⟨p,hp,he⟩ := ih i j
    obtain ⟨q,hq,hf⟩ := ig i j
    exact ⟨p-q,hp.sub hq,by intro x; rw [map_sub,he,hf]; simp only [Pi.sub_apply];ring⟩
  | @mul n f b _ ih =>
    cases b with
    | true =>
      obtain ⟨p,hp,he⟩ := ih (i+1) j
      refine ⟨p,by rw [show n+1+i+j=n+(i+1)+j by omega];exact hp,?_⟩
      intro x
      rw [he]
      simp only [mono,pow_succ,Pi.mul_apply]
      ring
    | false =>
      obtain ⟨p,hp,he⟩ := ih i (j+1)
      refine ⟨p,by rw [show n+1+i+j=n+i+(j+1) by omega];exact hp,?_⟩
      intro x
      rw [he]
      simp only [mono,pow_succ,Pi.mul_apply]
      ring

theorem lead_eq (s : List Bool) (x : Frame) :
    lead s x = mono (s.count true) (s.count false) x := by
  induction s with
  | nil => simp [lead,mono]
  | cons b s ih =>
    rw [show lead (b::s) x = a b x * lead s x by simp [lead], ih]
    cases b <;> simp [mono,pow_succ] <;> ring

theorem rows (s : List Bool) (hne : s ≠ []) :
    ∃ p, Shape s.length p ∧ ∀ x : Frame,
      -tr s x - tr s (swap x) =
        val x (-(symmP (s.count true) (s.count false)) + 2*p) := by
  obtain ⟨p,hp,he⟩ := (expansion s hne).poly 0 0
  refine ⟨-p,hp.neg,?_⟩
  intro x
  rw [map_add,map_neg,map_mul,map_neg,he,symmVal]
  simp only [err,lead_eq]
  norm_num [mono,map_ofNat]
  ring
#print axioms rows
end OrbRows

namespace OrbRows
open Polynomial Matrix
def letter (c d z u : ℂ) : M := !![c*z,c*u; -d*z,d*u]
def gen (c d z u : ℂ) (b : Bool) := if b then letter c d z u else letter c d u z

theorem letters (c d z u : ℂ) (hs : c+d=1) (hp : c*d=1) (hz : z*u=1) :
    ∃ x : Frame, x.A = gen c d z u ∧ x.t = z+u ∧ (swap x).A = gen c d u z := by
  have hc : c^2+d^2 = -1 := by linear_combination (c+d+1)*hs - 2*hp
  have hd (b : Bool) : (gen c d z u b).det = 2 := by
    cases b <;> simp [gen,letter,det_fin_two] <;> linear_combination 2*z*u*hp + 2*hz
  have ht : (gen c d z u true).trace + (gen c d z u false).trace = z+u := by
    simp [gen,letter,trace_fin_two]
    linear_combination (z+u)*hs
  have hm : (gen c d z u true).trace * (gen c d z u false).trace = (z+u)^2-3 := by
    simp [gen,letter,trace_fin_two]
    linear_combination z*u*hc + (z^2+u^2)*hp - 3*hz
  have he (b v : Bool) (h : b ≠ v) : (gen c d z u b * gen c d z u v).trace =
      -(gen c d z u b).trace * (gen c d z u v).trace - 2 := by
    cases b <;> cases v <;> simp [gen,letter,trace_fin_two] at h ⊢ <;>
      linear_combination 2*z*u*hc - 2*hz
  refine ⟨⟨gen c d z u,z+u,hd,ht,hm,he⟩,rfl,rfl,?_⟩
  funext b
  cases b <;> rfl

def raw (c d z u : ℂ) (s : List Bool) := ((s.map (gen c d z u)).prod).trace
theorem pairedRead (s : List Bool) (p : P)
    (h : ∀ x, -tr s x - tr s (swap x) = val x p)
    (c d z u : ℂ) (hs : c+d=1) (hp : c*d=1) (hz : z*u=1) :
    -raw c d z u s - raw c d u z s = p.eval₂ (Int.castRingHom ℂ) (z+u) := by
  obtain ⟨x,hx,ht,hv⟩ := letters c d z u hs hp hz
  simpa [tr,prod,raw,hx,hv,val,ht] using h x
#print axioms pairedRead
end OrbRows
/- Local copies of the determinant and auxiliary trace arguments checked in Late. -/
namespace OrbRowsAux
abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
end OrbRowsAux
namespace OrbRowsAux
open Polynomial Matrix
abbrev F := ZMod 2
variable {n : ℕ}

def sample {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial R) :=
  if r = 0 then p.coeff 0 else (taylor 1 p).coeff (2*(r-1))

theorem sample_map {R : Type*} [CommRing R] (r : ℕ) (p : Polynomial ℤ) :
    sample r (p.map (Int.castRingHom R)) = Int.castRingHom R (sample r p) := by
  unfold sample
  split
  · rw [coeff_map]
  · rw [←coeff_map,map_taylor,map_one]

def tests (r : Fin n → ℕ) : Polynomial ℚ →ₗ[ℚ] (Fin n → ℚ) where
  toFun p j := sample (r j) p
  map_add' p q := by
    ext j
    unfold sample
    by_cases h : r j = 0 <;> simp [h]
  map_smul' c p := by
    ext j
    unfold sample
    by_cases h : r j = 0 <;> simp [h]

theorem lift_tests (r : Fin n → ℕ) (P : Fin n → Polynomial ℤ)
    (hzero : ∀ i j, j < i → sample (r j) ((P i).map (Int.castRingHom F)) = 0)
    (hone : ∀ i, sample (r i) ((P i).map (Int.castRingHom F)) = 1) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  let A := Matrix.of fun i j => sample (r j) (P i)
  let B := (Int.castRingHom F).mapMatrix A
  have hu : B.IsUpperTriangular := by
    intro i j h
    exact (sample_map (R := F) (r j) (P i)).symm.trans (hzero i j h)
  have hd : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact Finset.prod_eq_one fun i _ => (sample_map (R := F) (r i) (P i)).symm.trans (hone i)
  have ha : A.det ≠ 0 := by
    intro h
    have e := (Int.castRingHom F).map_det A
    rw [h,map_zero] at e
    exact zero_ne_one (e.trans hd)
  have hq : ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using ha
  apply LinearIndependent.of_comp (tests r)
  have e : (tests r) ∘ (fun i => (P i).map (Int.castRingHom ℚ)) =
      ((Int.castRingHom ℚ).mapMatrix A).row := by
    funext i j
    exact sample_map (R := ℚ) (r j) (P i)
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hq

theorem read_factor (g : Polynomial F) (j k : ℕ) :
    sample (k+1) ((1+X^2)^j*g) = if j ≤ k then
      (taylor 1 g).coeff (2*k-2*j) else 0 := by
  have two : (2 : Polynomial F) = 0 := by
    have h : (2 : F) = 0 := by decide
    simpa [map_ofNat] using congrArg (C : F →+* Polynomial F) h
  have hs : taylor 1 (1+X^2 : Polynomial F) = X^2 := by
    rw [map_add,taylor_one,taylor_X_pow,C_1]
    calc
      _ = X^2 + 2*(X+1) := by ring
      _ = _ := by rw [two]; simp
  rw [sample,ite_eq_right (by omega),taylor_mul,taylor_pow,hs,←pow_mul,coeff_X_pow_mul']
  simp

/-- r=0 is reserved for the divided balanced row, if present.
The remaining r are j+1 in order of increasing minority count. -/
theorem minority_independent (r : Fin n → ℕ) (hr : StrictMono r) (P : Fin n → Polynomial ℤ)
    (h : ∀ i, let p := (P i).map (Int.castRingHom F)
      (r i = 0 ∧ p.coeff 0 = 1) ∨
      ∃ j g, r i = j+1 ∧ p = (1+X^2)^j*g ∧ g.eval 1 = 1 ∧ p.coeff 0 = 0) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  apply lift_tests r
  · intro i k hk
    have u := hr hk
    rcases h i with ⟨h0,_⟩|⟨j,g,hj,hp,_,hz⟩
    · omega
    cases e : r k with
    | zero => simpa [sample] using hz
    | succ m =>
      rw [hp,read_factor,ite_eq_right (by omega)]
  · intro i
    rcases h i with ⟨h0,h1⟩|⟨j,g,hj,hp,hg,_⟩
    · simpa [sample,h0] using h1
    · rw [hj,hp,read_factor,ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero,hg]

#print axioms minority_independent
end OrbRowsAux
namespace OrbRowsAux
open Polynomial

/-- The power sums of two roots with sum T and product 1+T² in characteristic 2. -/
def powerSum : ℕ → Polynomial F
  | 0 => 0
  | 1 => X
  | n+2 => X*powerSum (n+1) - (1+X^2)*powerSum n

theorem powerSum_eval (n : ℕ) :
    (powerSum n).eval 0 = 0 ∧ (powerSum (n+1)).eval 0 = 0 ∧
    (powerSum (n+1)).eval 1 = 1 := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have e : (1:F)+1 = 0 := by decide
    rw [show powerSum (n+2) = X*powerSum (n+1) - (1+X^2)*powerSum n by rw [powerSum]]
    simp [ih.1,ih.2.1,ih.2.2,e]

/-- A balanced row divided by two has the indicated signed trace at zero. -/
def atZero : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n+2 => -atZero (n+1) - 4*atZero n

theorem odd_atZero (n : ℕ) : ((atZero (n+1) : ℤ) : F) = 1 := by
  have hm : (-1:F) = 1 := by decide
  have h4 : ((4:ℤ):F) = 0 := by decide
  induction n with
  | zero => simp [atZero,hm]
  | succ n ih =>
    rw [show atZero (n+2) = -atZero (n+1) - 4*atZero n by rw [atZero],Int.cast_sub,Int.cast_neg,Int.cast_mul,ih]
    rw [h4,zero_mul,sub_zero,hm]

/-- Sufficient arithmetic data for rational independence. The first branch
handles a divided balanced row. All others use their minority count j. -/
theorem independence {n : ℕ} (r : Fin n → ℕ) (hr : StrictMono r) (P : Fin n → Polynomial ℤ)
    (h : ∀ i, (r i = 0 ∧ ∃ k, (P i).eval 0 = (-1)^(k+2)*atZero (k+1)) ∨
      ∃ j k, r i = j+1 ∧ (P i).map (Int.castRingHom F) =
        (1+X^2)^j * powerSum (k+1)) :
    LinearIndependent ℚ (fun i => (P i).map (Int.castRingHom ℚ)) := by
  apply minority_independent r hr
  intro i
  rcases h i with ⟨hi,k,hk⟩|⟨j,k,hi,hk⟩
  · refine Or.inl ⟨hi,?_⟩
    rw [coeff_zero_eq_eval_zero,eval_zero_map,hk]
    have hm : (-1:F) = 1 := by decide
    simp [hm,odd_atZero]
  · refine Or.inr ⟨j,powerSum (k+1),hi,hk,(powerSum_eval k).2.2,?_⟩
    rw [hk,coeff_zero_eq_eval_zero,eval_mul,(powerSum_eval k).2.1,mul_zero]

#print axioms odd_atZero
#print axioms independence
end OrbRowsAux
namespace OrbRowsAux
open Matrix

def order (A B : M ℂ) (s : List Bool) : M ℂ :=
  (s.map fun b => if b then A else B).prod

theorem opposite (A : M ℂ) (s : List Bool) :
    order A (-A) s = ((-1:ℂ)^(s.count false)) • A^s.length ∧
    order (-A) A s = ((-1:ℂ)^(s.count true)) • A^s.length := by
  induction s with
  | nil => simp [order]
  | cons b l ih =>
    have e (U V : M ℂ) : order U V (b::l) = (if b then U else V)*order U V l := by
      simp [order]
    rw [e,e,ih.1,ih.2]
    cases b <;> simp [pow_succ']

theorem trace_step (A U : M ℂ) :
    (A^2 * U).trace = A.trace * (A*U).trace - A.det*U.trace := by
  simp [sq,Matrix.trace_fin_two, Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem trace_rec (U : M ℂ) (ht : U.trace = -1) (hd : U.det = 4) (n : ℕ) :
    (U^n).trace = (atZero n : ℂ) := by
  have aux (k : ℕ) : (U^k).trace = (atZero k : ℂ) ∧ (U^(k+1)).trace = (atZero (k+1) : ℂ) := by
    induction k with
    | zero => norm_num [atZero,ht,Matrix.trace_one]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      rw [show k+2=2+k by omega,pow_add,trace_step,ht,hd,←pow_succ',ih.2,ih.1,
        show 2+k=k+2 by omega,show atZero (k+2) = -atZero (k+1) - 4*atZero k by rw [atZero]]
      push_cast
      ring
  exact (aux n).1

theorem balanced_zero (A : M ℂ) (ht : (A^2).trace = -1) (hd : (A^2).det = 4)
    (s : List Bool) (q : ℕ) (hp : s.count true = q) (hn : s.count false = q) :
    (-(order A (-A) s).trace - (order (-A) A s).trace)/2 =
      (-1:ℂ)^(q+1) * (atZero q : ℂ) := by
  have hc (l : List Bool) : l.count true + l.count false = l.length := by
    induction l with
    | nil => simp
    | cons v l ih => cases v <;> simp <;> omega
  have hl : s.length = 2*q := by have := hc s; omega
  rw [(opposite A s).1,(opposite A s).2,hp,hn,hl,pow_mul,
    Matrix.trace_smul,trace_rec _ ht hd]
  simp only [smul_eq_mul,pow_succ]
  ring

#print axioms balanced_zero
end OrbRowsAux

namespace OrbRows
open Polynomial Matrix
open OrbRowsAux (F atZero powerSum)
def t0 : ℂ := (Real.sqrt 3 : ℝ)
theorem t0sq : t0^2 = 3 := by
  unfold t0
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  norm_num
def U : M := !![0,-2;1,t0]
theorem Utrace : U.trace = t0 := by simp [U,trace_fin_two]
theorem Udet : U.det = 2 := by simp [U,det_fin_two]
theorem Usq : (U^2).trace = -1 := by
  simp [sq,U,trace_fin_two]
  linear_combination t0sq

def atOrigin : Frame where
  A b := if b then U else -U
  t := 0
  det b := by cases b <;> simp [U,det_fin_two]
  sum := by simp
  mul := by norm_num [Utrace,← sq,t0sq]
  mix b d h := by
    have ht : (U*U).trace = -1 := by rw [← sq,Usq]
    cases b <;> cases d <;> simp at h <;> norm_num [ht,Utrace] <;> norm_num [← sq,t0sq]

theorem atOriginVal (s : List Bool) (p : P) (q : ℕ)
    (ht : s.count true = q) (hf : s.count false = q)
    (h : ∀ x, -tr s x - tr s (swap x) = val x (p+p)) :
    p.eval 0 = (-1)^(q+1)*atZero q := by
  have hd : (U^2).det = 4 := by rw [det_pow,Udet];norm_num
  have e := OrbRowsAux.balanced_zero U Usq hd s q ht hf
  have a : tr s atOrigin = (OrbRowsAux.order U (-U) s).trace := by
    have hh : atOrigin.A = (fun v : Bool => if v then U else -U) := by
      funext v; cases v <;> rfl
    simp [tr,prod,hh,OrbRowsAux.order]
  have b : tr s (swap atOrigin) = (OrbRowsAux.order (-U) U s).trace := by
    have hh : (swap atOrigin).A = (fun v : Bool => if v then -U else U) := by
      funext v; cases v <;> rfl
    simp [tr,prod,hh,OrbRowsAux.order]
  have hv : val atOrigin p = (↑(p.eval 0) : ℂ) := by
    change p.eval₂ (Int.castRingHom ℂ) 0 = _
    rw [← eval_map,eval_zero_map]
    rfl
  rw [← a,← b,h,map_add,hv] at e
  have h2 : (↑(p.eval 0) : ℂ) = (-1:ℂ)^(q+1)*atZero q := by
    linear_combination e
  exact_mod_cast h2

abbrev red := Int.castRingHom F
theorem twoZ : (2 : Polynomial F) = 0 := by
  simpa [map_ofNat] using congrArg (C : F →+* Polynomial F) (show (2:F) = 0 by decide)
theorem negZ (p : Polynomial F) : -p = p := by
  have h : p+p = 0 := by rw [←two_mul,twoZ,zero_mul]
  exact neg_eq_of_add_eq_zero_left h
theorem redD : D.map red = 1 + X^2 := by
  unfold D
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,show (3:P)=2+1 by norm_num,
    Polynomial.map_add,Polynomial.map_one,show Polynomial.map red (2:P)=0 by
      rw [Polynomial.map_ofNat,twoZ],
    zero_add,sub_eq_add_neg,negZ,add_comm]
theorem redLuc (n : ℕ) : (luc n).map red = powerSum n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [luc,powerSum,Polynomial.map_ofNat,twoZ]
  | one => simp [luc,powerSum]
  | more n h g => rw [luc,powerSum,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      redD,Polynomial.map_X,h,g]

def minority (s : List Bool) := min (s.count true) (s.count false)
def scaled (n j : ℕ) (p : P) := if 2*j=n then p+p else p
def index (n j : ℕ) := if 2*j=n then 0 else j+1

theorem count_length (s : List Bool) : s.count true + s.count false = s.length := by
  induction s with
  | nil => simp
  | cons b l ih => cases b <;> simp <;> omega

def Test (r : ℕ) (p : P) :=
  (r = 0 ∧ ∃ k, p.eval 0 = (-1)^(k+2)*atZero (k+1)) ∨
  ∃ j k, r = j+1 ∧ p.map red = (1+X^2)^j * powerSum (k+1)

theorem normalize (s : List Bool) (n j : ℕ) (hn : 0<n) (hl : s.length=n) (hj : minority s=j) :
    ∃ p, Shape n p ∧ Test (index n j) p ∧
      ∀ x, -tr s x - tr s (swap x) = val x (scaled n j p) := by
  have hc := (count_length s).trans hl
  unfold minority at hj
  obtain ⟨p,hp,h⟩ := rows s (by intro he; simp [he] at hl;omega)
  rw [hl] at hp
  unfold symmP at h
  rw [hj,hc] at h
  by_cases he : 2*j=n
  · let q := p-D^j
    have hq : Shape n q := by
      apply hp.sub
      simpa [he] using Shape.one.power j
    have ha : ∀ x, -tr s x - tr s (swap x) = val x (q+q) := by
      intro x
      rw [h,←he,Nat.sub_self,luc]
      congr 1
      unfold q
      ring
    refine ⟨q,hq,Or.inl ⟨by simp [index,he], j-1,?_⟩,by simpa [scaled,he] using ha⟩
    rw [show j-1+2=j+1 by omega,show j-1+1=j by omega]
    exact atOriginVal s q j (by omega) (by omega) ha
  · let q := -(D^j * luc (n-2*j)) + 2*p
    have hq : Shape n q := by
      unfold q
      rw [two_mul p]
      refine Shape.add (Shape.neg ?_) (hp.add hp)
      have hh := (lucShape (n-2*j)).power j
      rwa [show 2*j+(n-2*j)=n by omega] at hh
    refine ⟨q,hq,Or.inr ⟨j,n-2*j-1,by simp [index,he],?_⟩,by simpa [scaled,he,q] using h⟩
    unfold q
    rw [Polynomial.map_add,Polynomial.map_neg,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,redD,redLuc,negZ,show Polynomial.map red (2:P)=0 by
        rw [Polynomial.map_ofNat,twoZ],
      zero_mul,add_zero,show n-2*j-1+1=n-2*j by omega]
#print axioms normalize
end OrbRows

namespace OrbRows
open Polynomial Submodule Module
abbrev Idx (n : ℕ) := Fin (n/2+1)
def powers (n : ℕ) (j : Idx n) : Polynomial ℚ := X^(n-2*j.val)
abbrev rational (p : P) := p.map (Int.castRingHom ℚ)
theorem in_span {n : ℕ} {p : P} (h : Shape n p) :
    rational p ∈ span ℚ (Set.range (powers n)) := by
  rw [(rational p).as_sum_support_C_mul_X_pow]
  apply Submodule.sum_mem
  intro k hk
  have hh := h k (by
    intro e
    apply mem_support_iff.mp hk
    rw [rational,coeff_map,e,map_zero])
  rw [← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply subset_span
  exact ⟨⟨(n-k)/2,by omega⟩,by change X^(n-2*((n-k)/2)) = (X:Polynomial ℚ)^k; rw [show n-2*((n-k)/2)=k by omega]⟩

def rotate (n : ℕ) (i : Idx n) : Idx n :=
  ⟨if n%2=0 then (if i.val=0 then n/2 else i.val-1) else i.val,
    by split_ifs <;> omega⟩

theorem perm (n : ℕ) : Function.Bijective (rotate n) := by
  have hin : Function.Injective (rotate n) := by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    simp only [rotate] at e
    split_ifs at e <;> omega
  exact ⟨hin,Finite.surjective_of_injective hin⟩

theorem ordered (n : ℕ) : StrictMono (fun i => index n (rotate n i).val) := by
  intro i j h
  change i.val < j.val at h
  have h₁ := i.isLt
  have h₂ := j.isLt
  simp only [index,rotate]
  split_ifs <;> omega

theorem independent (n : ℕ) (p : Idx n → P) (ht : ∀ i, Test (index n i.val) (p i)) :
    LinearIndependent ℚ (fun i => rational (scaled n i.val (p i))) := by
  have hi : LinearIndependent ℚ (fun i => rational (p i)) := by
    apply (linearIndependent_equiv (Equiv.ofBijective (rotate n) (perm n))).mp
    exact OrbRowsAux.independence _ (ordered n) (fun i => p (rotate n i)) (fun i => ht _)
  let c : Idx n → ℚ := fun i => if 2*i.val=n then 2 else 1
  have hc (i : Idx n) : IsRightRegular (c i) := by
    have hn : c i ≠ 0 := by unfold c;split <;> norm_num
    exact (isUnit_iff_ne_zero.mpr hn).isRegular.right
  have he : (fun i : Idx n => rational (scaled n i.val (p i))) =
      c • (fun i => rational (p i)) := by
    funext i
    change rational (scaled n i.val (p i)) = c i • rational (p i)
    by_cases h : 2*i.val=n <;> simp [scaled,c,rational,h,two_smul]
  rw [he]
  exact hi.smul_of_isRightRegular hc

theorem basis (n : ℕ) (hn : 0<n) (s : Idx n → List Bool)
    (hl : ∀ j, (s j).length = n) (hj : ∀ j, minority (s j) = j.val) :
    ∃ p : Idx n → P, (∀ j (c d z u : ℂ), c+d=1 → c*d=1 → z*u=1 →
      -raw c d z u (s j) - raw c d u z (s j) = (p j).eval₂ (Int.castRingHom ℂ) (z+u)) ∧
      LinearIndependent ℚ (fun j => rational (p j)) ∧
      span ℚ (Set.range (fun j => rational (p j))) = span ℚ (Set.range (powers n)) := by
  choose p hp ht he using fun j : Idx n => normalize (s j) n j.val hn (hl j) (hj j)
  have hi := independent n p ht
  refine ⟨fun j => scaled n j.val (p j),fun j => pairedRead _ _ (he j),hi,?_⟩
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (powers n))
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply in_span
    change Shape n (scaled n j.val (p j))
    unfold scaled
    split
    · exact (hp j).add (hp j)
    · exact hp j
  · rw [finrank_span_eq_card hi]
    exact finrank_range_le_card (R := ℚ) (powers n)
#print axioms basis
end OrbRows

/- The white filter. Auxiliary flat moments use the proof of Fourier.lean at q = 0. -/

noncomputable section
open Complex Real Metric MeasureTheory Finset
open scoped ComplexConjugate
namespace OrbFlat

abbrev q : ℂ := 0
abbrev K := poissonKernel 0 q

theorem inside : q ∈ ball (0:ℂ) 1 := by
  norm_num [q,mem_ball]
theorem cont : ContinuousOn K (sphere 0 |(1:ℝ)|) := by
  apply continuousOn_poissonKernel_sphere
  norm_num [q,mem_sphere]

theorem monomial (n : ℕ) :
    circleAverage (fun z => K z • z^n) 0 1 = q^n := by
  have h : Differentiable ℂ (fun z : ℂ => z^n) := by fun_prop
  exact h.diffContOnCl.circleAverage_poissonKernel_smul inside

def pair (i j : ℕ) (z : ℂ) := K z • (z^i * conj (z^j))

theorem integrable (i j : ℕ) : CircleIntegrable (pair i j) 0 1 := by
  apply ContinuousOn.circleIntegrable'
  exact cont.smul (show ContinuousOn (fun z : ℂ => z^i * conj (z^j)) (sphere 0 |(1:ℝ)|) by fun_prop)

theorem moment_ge (i j : ℕ) (h : j ≤ i) :
    circleAverage (pair i j) 0 1 = q^(i-j) := by
  rw [← monomial]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have hu : z * conj z = 1 := by rw [mul_conj',hn]; norm_num
  unfold pair
  rw [show z^i = z^(i-j)*z^j by rw [← pow_add,Nat.sub_add_cancel h],
    mul_assoc, map_pow, ← mul_pow, hu, one_pow,mul_one]

theorem moment (i j : ℕ) :
    circleAverage (pair i j) 0 1 = q^(i-j+(j-i)) := by
  rcases le_total j i with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,moment_ge _ _ h]
  rw [Nat.sub_eq_zero_of_le h,zero_add]
  have he := (conjCLE : ℂ →L[ℝ] ℂ).circleAverage_comp_comm (integrable j i)
  rw [moment_ge _ _ h] at he
  have hf : (conjCLE : ℂ →L[ℝ] ℂ) ∘ pair j i = pair i j := by
    funext z
    simp [pair,Complex.real_smul,mul_comm]
  rw [hf] at he
  simpa [q] using he

theorem weight (z : ℂ) (hz : ‖z‖ = 1) :
    K z = (1-(0:ℝ)^2)/‖1-q*z‖^2 := by
  have hu : z * conj z = 1 := by rw [mul_conj',hz]; norm_num
  have hd : ‖z-q‖ = ‖1-q*z‖ := by
    calc
      _ = ‖z * conj (z-q)‖ := by rw [norm_mul,norm_conj,hz,one_mul]
      _ = _ := by rw [map_sub,mul_sub,hu]; simp [q]
  unfold K
  rw [poissonKernel_def,sub_zero,sub_zero,hz,hd]
  norm_num

def term (a : ℕ → ℂ) (i j : ℕ) := (a i * conj (a j)) • pair i j

theorem energy (a : ℕ → ℂ) (s : Finset ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) * q^(i-j+(j-i))) =
      circleAverage (fun z : ℂ => ((‖∑ i ∈ s, a i * z^i‖^2 *
         ((1-(0:ℝ)^2)/‖1-q*z‖^2) : ℝ) : ℂ)) 0 1 := by
  have ht (i j : ℕ) : CircleIntegrable (term a i j) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    exact ((continuousOn_const (c := a i * conj (a j))).smul (cont.smul (show ContinuousOn (fun z : ℂ => z^i * conj (z^j)) (sphere 0 |(1:ℝ)|) by fun_prop)))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, circleAverage (term a i j) 0 1 := by
      simp only [term,circleAverage_smul,moment,smul_eq_mul]
    _ = circleAverage (∑ i ∈ s, ∑ j ∈ s, term a i j) 0 1 := by
      rw [circleAverage_sum (fun i _ => CircleIntegrable.sum s (fun j _ => ht i j))]
      simp_rw [circleAverage_sum (fun j _ => ht _ j)]
    _ = _ := by
      apply circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
      dsimp only
      rw [← weight z hn,ofReal_mul,ofReal_pow,← mul_conj',map_sum]
      simp only [Finset.sum_apply,term,Pi.smul_apply,pair,Complex.real_smul,smul_eq_mul,
        sum_mul,mul_sum,map_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring




end OrbFlat



namespace OrbWhite

def poly (a : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) := ∑ i ∈ s, a i * z^i
theorem parseval (a : ℕ → ℂ) (s : Finset ℕ) :
    circleAverage (fun z => (↑(‖poly a s z‖^2) : ℂ)) 0 1 =
      ∑ i ∈ s, (↑(‖a i‖^2) : ℂ) := by
  have e := OrbFlat.energy a s
  simp only [OrbFlat.q,zero_mul,sub_zero,norm_one,one_pow,div_one,mul_one,
    zero_pow (by decide : (2:ℕ)≠0)] at e
  unfold poly
  rw [← e]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp [mul_conj']
  · intro j _ h
    rw [zero_pow (by omega : i-j+(j-i) ≠ 0),mul_zero]

def weight (z : ℂ) := (1-(1/2:ℝ)^2)/‖1-(1/2:ℂ)*z‖^2
theorem cancel (z : ℂ) (hz : ‖z‖=1) :
    ‖z-2‖^2 * weight z = 3 := by
  have hn : z-2 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hz
    norm_num at hz
  unfold weight
  rw [show 1-(1/2:ℂ)*z=(-1/2:ℂ)*(z-2) by ring,norm_mul]
  have hp := norm_ne_zero_iff.mpr hn
  norm_num
  field_simp
  ring

theorem white (a : ℕ → ℂ) (s : Finset ℕ) :
    circleAverage (fun z : ℂ => (↑(‖(z-2)*poly a s z‖^2 * weight z) : ℂ)) 0 1 =
      3 * ∑ i ∈ s, (↑(‖a i‖^2) : ℂ) := by
  rw [← parseval]
  change _ = (3:ℂ) • circleAverage (fun z => (↑(‖poly a s z‖^2) : ℂ)) 0 1
  rw [← circleAverage_smul]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖=1 := by simpa [mem_sphere] using hz
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  rw [mul_right_comm,cancel z hn,ofReal_mul]
  norm_num
#print axioms parseval
#print axioms cancel
#print axioms white
end OrbWhite

namespace OrbWhite
theorem bounds (z : ℂ) (hz : ‖z‖ = 1) : 1/3 ≤ weight z ∧ weight z ≤ 3 := by
  have hi := norm_sub_le z (2:ℂ)
  have lo := norm_sub_norm_le (2:ℂ) z
  rw [norm_sub_rev] at lo
  norm_num [hz] at hi lo
  have he := cancel z hz
  have ha : 1 ≤ ‖z-2‖^2 := by nlinarith
  have hb : ‖z-2‖^2 ≤ 9 := by nlinarith [norm_nonneg (z-2)]
  have hw : 0 ≤ weight z := by unfold weight; norm_num; positivity
  constructor <;> nlinarith
#print axioms bounds
end OrbWhite




noncomputable section
open Filter Topology Real
namespace OrbTowerRate

/-- P includes the dyadic weight for its positive degree. -/
def rate (T : ℕ → ℝ) (N : ℕ) := Real.log (1+√(T N))/(N:ℝ)

theorem mono {T U : ℕ → ℝ} (N : ℕ) (h : T N ≤ U N) : rate T N ≤ rate U N :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (add_le_add_right (Real.sqrt_le_sqrt h) _)) (by positivity)

theorem cap {T : ℕ → ℝ} {A x : ℝ} (ha : 0 ≤ A) (hx : 1 ≤ x)
    (h : ∀ᶠ N : ℕ in atTop, T N ≤ A * x^(2*N)) :
    ∀ᶠ N : ℕ in atTop, rate T N ≤ Real.log (1+√A)/(N:ℝ)+ Real.log x := by
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hN hpos
  have hv : 0 < (N:ℝ) := by positivity
  have hp : 0 < x := by linarith
  have he : 1 + √(T N) ≤ (1+√A)*x^N := by
    have hh := Real.sqrt_le_sqrt hN
    rw [mul_comm 2 N,pow_mul,Real.sqrt_mul ha,Real.sqrt_sq (by positivity)] at hh
    nlinarith [show 1 ≤ x^N from one_le_pow₀ hx]
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  unfold rate
  apply (div_le_iff₀ hv).mpr
  rw [add_mul,div_mul_cancel₀ _ hv.ne',mul_comm (Real.log x)]
  exact hh

theorem tower {ι : Type*} [Nonempty ι] (T : ℕ → ℝ) (P : ι → ℕ → ℝ)
    (b : ι → ℝ) (B : ℝ) (H : ℝ → ℝ)
    (hs : ∀ N, HasSum (fun i => P i N) (T N)) (hp : ∀ i N, 0 ≤ P i N)
    (hB : IsLUB (Set.range b) B) (hb : ∀ i, 0 ≤ b i)
    (h0 : H 0 = 1) (h1 : 1 ≤ H B) (hc : ContinuousAt H B)
    (upper : ∃ A : ι → ℝ, Summable A ∧ (∀ i, 0 ≤ A i) ∧
      ∀ᶠ N : ℕ in atTop, ∀ i, P i N ≤ A i * H B ^ (2*N))
    (lower : ∀ i, 0 < b i → Tendsto (rate (P i)) atTop (𝓝 (Real.log (H (b i))))) :
    Tendsto (rate T) atTop (𝓝 (Real.log (H B))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hl : Tendsto (fun t => Real.log (H t)) (𝓝 B) (𝓝 (Real.log (H B))) :=
      hc.tendsto.log (by linarith)
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := ((hB.frequently_nhds_mem (Set.range_nonempty b)).and_eventually
      (hl.eventually (lt_mem_nhds ha))).exists
    rcases (hb i).eq_or_lt with h|h
    · rw [← h,h0,Real.log_one] at hi
      exact Eventually.of_forall fun N => hi.trans_le
        (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (by positivity))
    filter_upwards [(lower i h).eventually (lt_mem_nhds hi)] with N hN
    exact hN.trans_le (mono (T := P i) (U := T) N (le_hasSum (hs N) i fun j _ => hp j N))
  · intro a ha
    obtain ⟨A,hA,hpA,h⟩ := upper
    have hcap : ∀ᶠ N : ℕ in atTop, T N ≤ (∑' i, A i) * H B ^ (2*N) := by
      filter_upwards [h] with N hN
      exact hasSum_le (fun i => hN i) (hs N) (hA.hasSum.mul_right _)
    have ht : Tendsto (fun N : ℕ => Real.log (1+√(∑' i, A i))/(N:ℝ)+ Real.log (H B))
        atTop (𝓝 (Real.log (H B))) := by
      simpa only [zero_add] using
        ((tendsto_const_nhds (x := Real.log (1+√(∑' i, A i)))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (Real.log (H B))
    filter_upwards [cap (tsum_nonneg hpA) h1 hcap,ht.eventually (gt_mem_nhds ha)] with N hn hu
    exact hn.trans_lt hu
#print axioms tower
end OrbTowerRate


namespace OrbRows
open scoped ComplexConjugate
open Polynomial
def phase := Complex.exp (((-(Real.pi/3) : ℝ) : ℂ)*Complex.I)

theorem phase_basis (n : ℕ) (hn : 0<n) (s : Idx n → List Bool)
    (hl : ∀ j, (s j).length = n) (hj : ∀ j, minority (s j) = j.val) :
    ∃ p : Idx n → P, (∀ j (z : ℂ), ‖z‖=1 →
      -raw phase (conj phase) z z⁻¹ (s j) - raw phase (conj phase) z⁻¹ z (s j) =
        (p j).eval₂ (Int.castRingHom ℂ) (z+z⁻¹)) ∧
      LinearIndependent ℚ (fun j => rational (p j)) ∧
      Submodule.span ℚ (Set.range (fun j => rational (p j))) =
        Submodule.span ℚ (Set.range (powers n)) := by
  obtain ⟨p,he,hli,hspan⟩ := basis n hn s hl hj
  refine ⟨p,?_,hli,hspan⟩
  intro j z hz
  apply he
  · rw [Complex.add_conj]
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg,Real.cos_pi_div_three]
    norm_num
  · rw [Complex.mul_conj']
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  · apply mul_inv_cancel₀
    intro h
    simp [h] at hz
#print axioms phase_basis
end OrbRows
namespace OrbTowerRate
def cost (j : ℕ) := (1/2:ℝ)^j * ((j:ℝ)+1)^2 * (Real.log ((j:ℝ)+4))^2

theorem cost_summable : Summable cost := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h := summable_pow_mul_geometric_of_norm_lt_one 4 hr
  have hs : Summable (fun j : ℕ => ((↑(j+4:ℕ):ℝ)^4 * (1/2:ℝ)^(j+4))) :=
    (summable_nat_add_iff 4).mpr h
  apply Summable.of_nonneg_of_le (fun j => by unfold cost; positivity) _ (hs.mul_left 16)
  intro j
  unfold cost
  have hj : 0 ≤ (j:ℝ) := by positivity
  have h1 : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+4)^2 := by nlinarith
  have h2 : (Real.log ((j:ℝ)+4))^2 ≤ ((j:ℝ)+4)^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    linarith [Real.log_le_sub_one_of_pos (show 0 < (j:ℝ)+4 by positivity)]
  calc
    _ ≤ (1/2:ℝ)^j * ((j:ℝ)+4)^2 * ((j:ℝ)+4)^2 := by gcongr
    _ = _ := by rw [pow_add]; push_cast; ring
#print axioms cost_summable
end OrbTowerRate

