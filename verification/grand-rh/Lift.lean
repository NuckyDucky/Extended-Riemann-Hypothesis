import Mathlib
/- Signed integer trace powers, and 23-adic lifting of the even normalized trace.
   Serre's characteristic polynomial congruence is an INPUT. No analytic assumptions. -/
open Polynomial
namespace Delta23
variable {R : Type*} [CommRing R]

def power (a d : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n+2 => a * power a d (n+1) - d * power a d n

theorem reduce_power (a d : ℤ) (b e : ZMod 23)
    (ha : (a : ZMod 23) = b) (hd : (d : ZMod 23) = e) (m : ℕ) :
    ((power a d m : ℤ) : ZMod 23) = power b e m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [power]
  | one => simp [power, ha]
  | more n ih ih' => simp only [power, Int.cast_sub, Int.cast_mul, ha, hd, ih, ih']

/-- q represents the second normalized power. The extra equation avoids division. -/
theorem decode (t d q : ZMod 23)
    (h : (t = 2 ∧ d = 1) ∨ (t = 0 ∧ d = -1) ∨ (t = -1 ∧ d = 1))
    (eq : (q+2)*d=t^2) :
    (q=2 ∧ t=2 ∨ q= -2 ∧ t=0 ∨ q= -1 ∧ t= -1) ∧
    (q^2-2 = if t = -1 then -1 else 2) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have e : q=2 := by linear_combination eq
    rw [e]; decide
  · have e : q= -2 := by linear_combination -eq
    rw [e]; decide
  · have e : q= -1 := by linear_combination eq
    rw [e]; decide

/- Evaluate consecutive Chebyshev polynomials and their derivatives at an integer. -/
def jet (x : ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (2, 0, x, 1)
  | n+1 =>
    let (a,b,c,d) := jet x n
    (c,d,x*c-a,c+x*d-b)

local notation "D" => Polynomial.Chebyshev.C
noncomputable def atJet (R : Type*) [CommRing R] (x : ℤ) (n : ℕ) : R × R × R × R :=
  ((D R n).eval x, (derivative (D R n)).eval x,
    (D R (n+1)).eval x, (derivative (D R (n+1))).eval x)

theorem transfer (x : ℤ) (n : ℕ) : atJet R x n =
    (((jet x n).1 : R), ((jet x n).2.1 : R), ((jet x n).2.2.1 : R), ((jet x n).2.2.2 : R)) := by
  induction n with
  | zero => simp [atJet, jet]
  | succ n ih =>
    simp only [atJet, Prod.mk.injEq] at ih
    unfold atJet
    rw [Nat.cast_succ, show (n:ℤ)+1+1=n+2 by ring, Chebyshev.C_add_two]
    simp only [derivative_sub, derivative_mul, derivative_X, eval_sub, eval_mul,
      eval_X, eval_add, one_mul, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, jet]
    simp

lemma fixed (c : R) (hc : c=2 ∨ c= -2 ∨ c= -1) :
    (D R 23).eval c = c ∧ (23:R) ∣ (derivative (D R 23)).eval c := by
  have key (x : ℤ) (hx : x=2 ∨ x= -2 ∨ x= -1) :
      (jet x 23).1 = x ∧ (jet x 23).2.1 = if x= -1 then -23 else 529 := by
    rcases hx with rfl|rfl|rfl <;> decide
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, (x=2 ∨ x= -2 ∨ x= -1) ∧ c=(x:R) := by
    rcases hc with rfl|rfl|rfl
    · exact ⟨2,by simp,by norm_num⟩
    · exact ⟨-2,by simp,by norm_num⟩
    · exact ⟨-1,by simp,by norm_num⟩
  have j := transfer (R:=R) x 23
  simp only [atJet, Prod.mk.injEq] at j
  norm_num only [Nat.cast_ofNat] at j
  rw [j.1, j.2.1, (key x hx).1, (key x hx).2]
  refine ⟨rfl,?_⟩
  split
  · exact ⟨-1,by norm_num⟩
  · exact ⟨23,by norm_num⟩

lemma improve (P : R[X]) (x c : R) (a : R) (ha : (23:R) ∣ a)
    (hx : a ∣ x-c) (hc : P.eval c = c) (hd : (23:R) ∣ (derivative P).eval c) :
    a*23 ∣ P.eval x - c := by
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=c)
  have h0 := congrArg (fun F : R[X] => (derivative F).eval c) hQ
  simp at h0
  have h1 := congrArg (fun F : R[X] => F.eval x) hQ
  simp only [eval_sub, eval_C, eval_mul, eval_X, hc] at h1
  rw [h1]
  apply mul_dvd_mul hx
  have h2 := (ha.trans hx).trans (sub_dvd_eval_sub x c Q)
  rw [h0] at hd
  simpa using dvd_add h2 hd

/-- Interpret R in the 23-local integers. For x=P₂ or P₄, the left polynomial
    evaluates the normalized power trace at the index multiplied by 23^r. -/
theorem tower (x c : R) (hc : c=2 ∨ c= -2 ∨ c= -1)
    (hx : (23:R) ∣ x-c) (r : ℕ) :
    (23:R)^(r+1) ∣ (D R (23^r)).eval x - c := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ' (23:ℤ), Chebyshev.C_mul, eval_comp, pow_succ (23:R) (r+1)]
    exact improve _ _ _ _ (dvd_pow_self _ (by omega)) ih (fixed c hc).1 (fixed c hc).2

#print axioms reduce_power
#print axioms decode
#print axioms tower
end Delta23
