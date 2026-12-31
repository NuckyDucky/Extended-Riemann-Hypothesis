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
    cases b <;> cases v <;> simp [gen,letter,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at h ⊢ <;>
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

