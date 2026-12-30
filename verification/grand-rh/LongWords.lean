import Mathlib

/-! An exact all-length dictionary for the ordered integral Hamilton product.
We store the most recent digit at the head. No recoding is needed between
successive multiplications. The modulus is odd and need not be prime. -/
namespace GrandRH.LongWords
open scoped Quaternion
local notation "H" => ℍ[ℤ]

def X (r a : ℤ) : H := ⟨1,a,r,-r*a⟩
def probe (r q m : ℤ) : H := ⟨0,2*r*q,-m*(1+r^2),q*(1-r^2)-(1+r^2)⟩

theorem pair (r q m a b : ℤ) :
    -(X r a * X r b * probe r q m).re = 2*r*(1+r^2)*(q*a+b-m) := by
  simp [X, probe]
  ring

theorem frame (f : H → H) (mul : ∀ x y, f (x*y) = f x * f y)
    (realpart : ∀ x, (f x).re = x.re) (r q m a b : ℤ) :
    -(f (X r a) * f (X r b) * f (probe r q m)).re = 2*r*(1+r^2)*(q*a+b-m) := by
  rw [← mul, ← mul, realpart, pair]

theorem size (r a : ℤ) :
    Quaternion.normSq (X r a) = (1+r^2)*(1+a^2) := by
  simp [X,Quaternion.normSq_def']
  ring

theorem nonzero (r a : ℤ) : X r a ≠ 0 := by
  intro h
  have hh := congrArg (fun x : H => x.re) h
  norm_num [X] at hh

def pack {q : ℕ} (r : ℤ) : List (Fin q) → H
  | [] => 1
  | d::ds => pack r ds * X r d.val

theorem concatenate {q : ℕ} (r : ℤ) (ds es : List (Fin q)) :
    pack r (es ++ ds) = pack r ds * pack r es := by
  induction es with
  | nil => simp [pack]
  | cons a es ih => simp [pack,ih,mul_assoc]

def reduce (M : ℕ) (u : H) : ℍ[ZMod M] :=
  ⟨u.re,u.imI,u.imJ,u.imK⟩

theorem reduce_mul (M : ℕ) (u v : H) :
    reduce M (u*v) = reduce M u * reduce M v := by
  apply Quaternion.ext <;> simp [reduce, sub_eq_add_neg]

def residue {R : Type*} [CommRing R] (r a z : R) : ℍ[R] := ⟨z,z*a,z*r,-z*r*a⟩

theorem push {R : Type*} [CommRing R] (r a b z : R) (h : 1+r^2 = 0) :
    residue r a z * residue r b 1 = residue r b (2*z) := by
  apply Quaternion.ext <;> simp [residue]
  · linear_combination -z * (1+a*b) * h
  · linear_combination z * (a-b) * h
  · ring
  · ring

theorem last {q M : ℕ} (r : ℤ) (h : 1 + (r : ZMod M)^2 = 0)
    (a : Fin q) (ds : List (Fin q)) :
    reduce M (pack r (a::ds)) = residue (r : ZMod M) a.val (2^ds.length) := by
  induction ds generalizing a with
  | nil => apply Quaternion.ext <;> simp [reduce,pack,X,residue]
  | cons b ds ih =>
    rw [pack, reduce_mul, ih]
    have hb : reduce M (X r a.val) = residue (r : ZMod M) a.val 1 := by
      apply Quaternion.ext <;> simp [reduce, X, residue]
    rw [hb,push _ _ _ _ h,List.length_cons,pow_succ']

theorem longer {q M : ℕ} (r : ℤ) (h : 1 + (r : ZMod M)^2 = 0)
    (a : Fin q) (ds : List (Fin q)) (nr : (r : ZMod M) ≠ 0) :
    pack r (a::ds) ≠ 1 := by
  intro e
  have he := last r h a ds
  rw [e] at he
  have x := congrArg (fun z : ℍ[ZMod M] => z.re) he
  have y := congrArg (fun z : ℍ[ZMod M] => z.imJ) he
  simp [reduce, residue] at x y
  rw [← x,one_mul] at y
  exact nr y.symm

theorem read_digit {q M : ℕ} (r : ℤ) (h : 1 + (r : ZMod M)^2 = 0)
    (u : ZMod M) (hu : u*2=1) (a : Fin q) (ds : List (Fin q)) :
    let w := reduce M (pack r (a::ds))
    u^ds.length * w.re = 1 ∧ w.imI = w.re * a.val := by
  rw [last r h]
  dsimp [residue]
  rw [← mul_pow,hu,one_pow]
  exact ⟨rfl,rfl⟩

theorem faithful {q M : ℕ} (le : q ≤ M) (r : ℤ) (h : 1 + (r : ZMod M)^2 = 0)
    (nr : (r : ZMod M) ≠ 0) (u : ZMod M) (hu : u*2=1) :
    Function.Injective (pack (q:=q) r) := by
  intro xs
  induction xs with
  | nil =>
    intro ys e
    cases ys with
    | nil => rfl
    | cons b bs => exact (longer r h b bs nr e.symm).elim
  | cons a as ih =>
    intro ys e
    cases ys with
    | nil => exact (longer r h a as nr e).elim
    | cons b bs =>
      obtain ⟨inv,xa⟩ := read_digit r h u hu a as
      have xb := (read_digit r h u hu b bs).2
      rw [← e] at xb
      have eq := congrArg (fun z : ZMod M => u^as.length * z) (xa.symm.trans xb)
      rw [← mul_assoc,← mul_assoc, inv, one_mul,one_mul] at eq
      have dig : a = b := by
        apply Fin.ext
        have hv := congrArg ZMod.val eq
        simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt le),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt le)] using hv
      subst b
      rw [pack,pack] at e
      exact congrArg (List.cons a) (ih (mul_right_cancel₀ (nonzero r a.val) e))

/-- Choose t≥1 and 1+(2t)^2≥q. -/
theorem even_parameter (q t : ℕ) (ht : 0 < t) (hle : q ≤ 1+(2*t)^2) :
    Function.Injective (pack (q:=q) (2*t)) := by
  let M := 1+(2*t)^2
  have h : 1 + ((↑(2*(t:ℤ)) : ZMod M))^2 = 0 := by
    push_cast
    have u := ZMod.natCast_self (1+(2*t)^2)
    push_cast at u
    exact u
  have nr : ((↑(2*(t:ℤ)) : ZMod M)) ≠ 0 := by
    have lt : 2*t < M := by dsimp [M]; nlinarith
    have hval := ZMod.val_natCast_of_lt lt
    have neq : ((↑(2*t) : ZMod M)) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hval
      omega
    push_cast at neq ⊢
    exact neq
  refine faithful hle _ h nr (-(2*t)*t) ?_
  push_cast at h
  linear_combination -h

theorem any_alphabet (q : ℕ) :
    Function.Injective (pack (q:=q) (2*((q:ℤ)+1))) := by
  simpa using even_parameter q (q+1) (by omega) (by nlinarith)

#print axioms pair
#print axioms frame
#print axioms size
#print axioms nonzero
#print axioms concatenate
#print axioms reduce_mul
#print axioms push
#print axioms last
#print axioms longer
#print axioms read_digit
#print axioms faithful
#print axioms even_parameter
#print axioms any_alphabet
end GrandRH.LongWords
