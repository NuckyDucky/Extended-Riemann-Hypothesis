import DottieWinding
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
noncomputable section
namespace FieldTarget.DottieMemory
open SuperZeta.Dottie SuperZeta.Reciprocal
open Complex

abbrev DC := DualNumber ℂ
def pack (z t : ℂ) : DC := ⟨z,t⟩
def sheet (m : ℤ) : ℂ := 2*(Real.pi:ℂ)*I*m
def put (u : ℂ) (m : ℤ) (p : DC) : DC :=
  pack p.fst (p.snd+p.fst*(u+sheet m))

/-- A genuine dual exponential followed by a fresh logarithm mark. -/
def leg (l u : ℂ) (m : ℤ) (p : DC) :=
  put u m (NormedSpace.exp (pack l 0 * p))

theorem leg_eq (l p u t : ℂ) (m : ℤ) (h : l*p = u) :
    leg l u m (pack p (p*t)) = pack (Complex.exp u) (Complex.exp u*(u*t+u+sheet m)) := by
  have hp : pack l 0 * pack p (p*t) = pack u (u*t) := by
    apply TrivSqZeroExt.ext
    · exact h
    · rw [DualNumber.snd_mul]
      change l*(p*t)+0*p = u*t
      rw [← mul_assoc,h,zero_mul,add_zero]
  have hx : NormedSpace.exp (pack u (u*t)) = pack (Complex.exp u) (Complex.exp u*(u*t)) := by
    rw [TrivSqZeroExt.exp_def]
    apply TrivSqZeroExt.ext
    · change NormedSpace.exp u+0 = Complex.exp u
      rw [add_zero,Complex.exp_eq_exp_ℂ]
    · change 0+NormedSpace.exp u*(u*t) = Complex.exp u*(u*t)
      rw [zero_add,Complex.exp_eq_exp_ℂ]
  rw [leg,hp,hx]
  apply TrivSqZeroExt.ext
  · rfl
  · change Complex.exp u*(u*t)+Complex.exp u*(u+sheet m) = _
    simp [pack]
    ring

theorem product_one {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    upperLog d * lowerLog d = 1 := by
  obtain ⟨hf,hm,_⟩ := dottie_fixed_multiplier hd he
  obtain ⟨hu,hv⟩ := centerline_lifts (show Real.cos d ≠ 0 by rw [← he];exact hd.1.ne')
  have h := (fixed_return_multiplier (L:=parameter d) (P:=(phasePair d).1)
    (M:=(phasePair d).2) hf).2
  change deriv (scalarReturn (parameter d)) (phasePair d).1 =
    (parameter d * (phasePair d).2) * (-parameter d * (phasePair d).1) at h
  rw [hu,hv,hm] at h
  exact h.symm

def circuit (d : ℝ) (i j k : ℤ) :=
  let p := (phasePair d).1
  let z := put (upperLog d) i (pack p 0)
  leg (parameter d) (upperLog d) k (leg (-parameter d) (lowerLog d) j z)

theorem circuit_eq {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (i j k : ℤ) :
    let u := upperLog d
    let p := (phasePair d).1
    circuit d i j k = pack p (p*(2*u+1+sheet (i+k)+u*sheet j)) := by
  obtain ⟨hu,hv⟩ := centerline_lifts (show Real.cos d ≠ 0 by rw [← he];exact hd.1.ne')
  have h0 (p : ℂ) : put (upperLog d) i (pack p 0) = pack p (p*(upperLog d+sheet i)) := by
    simp [put,pack]
    rfl
  dsimp only [circuit]
  change parameter d * Complex.exp (lowerLog d) = upperLog d at hu
  rw [h0,leg_eq _ _ _ _ _ hv,leg_eq _ _ _ _ _ hu]
  apply TrivSqZeroExt.ext
  · rfl
  · simp only [pack,TrivSqZeroExt.snd_mk,phasePair]
    congr 1
    unfold sheet
    push_cast
    linear_combination (upperLog d + 2*(Real.pi:ℂ)*I*i + 1) * product_one hd he

theorem fold_collision {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    circuit d 1 0 0 = circuit d 0 0 1 := by
  rw [circuit_eq hd he,circuit_eq hd he]
  rfl

/-- Scale only the incoming mark once per two-edge return. Scale 1 is
the original fresh rule. The ordinary pair is unchanged. -/
def block (d g : ℝ) (v : ℤ × ℤ) (z : DC) :=
  leg (parameter d) (upperLog d) v.1
    (leg (-parameter d) (lowerLog d) v.2 (pack z.fst ((g:ℂ)*z.snd)))

def upper (d : ℝ) (t : ℂ) := pack (Complex.exp (upperLog d)) (Complex.exp (upperLog d)*t)

def addMark (d : ℝ) (v : ℤ × ℤ) : ℂ :=
  1 + upperLog d + sheet v.1 + upperLog d * sheet v.2

theorem block_eq {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (g : ℝ) (v : ℤ × ℤ) (t : ℂ) :
    block d g v (upper d t) = upper d ((g:ℂ)*t + addMark d v) := by
  obtain ⟨hu,hv⟩ := centerline_lifts (show Real.cos d ≠ 0 by rw [← he];exact hd.1.ne')
  change parameter d * Complex.exp (lowerLog d) = upperLog d at hu
  change -parameter d * Complex.exp (upperLog d) = lowerLog d at hv
  have hx : pack (upper d t).fst ((g:ℂ)*(upper d t).snd) =
      pack (Complex.exp (upperLog d)) (Complex.exp (upperLog d)*((g:ℂ)*t)) := by
    simp only [upper,pack,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,mul_left_comm (g:ℂ)]
    rfl
  rw [block,hx,leg_eq _ _ _ _ _ hv,leg_eq _ _ _ _ _ hu]
  unfold upper
  congr 2
  unfold addMark
  linear_combination ((g:ℂ)*t+1) * product_one hd he

def trace (d g : ℝ) : List (ℤ × ℤ) → DC
  | [] => upper d 0
  | v :: vs => block d g v (trace d g vs)

theorem opposite_order {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (x y : ℤ × ℤ) : trace d 1 [x,y] = trace d 1 [y,x] := by
  simp only [trace,block_eq hd he,Complex.ofReal_one,one_mul,zero_add]
  rw [add_comm]

open Polynomial

def poly (f : ℤ × ℤ → ℤ) : List (ℤ × ℤ) → Polynomial ℤ
  | [] => 0
  | v::vs => C (f v) + X * poly f vs

def normReading (d g : ℝ) : List (ℤ × ℤ) → ℂ
  | [] => 0
  | v::vs => (g:ℂ)*normReading d g vs + addMark d v

theorem trace_eq {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (g : ℝ) (l : List (ℤ × ℤ)) :
    trace d g l = upper d (normReading d g l) := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [trace,ih,block_eq hd he,normReading]

def val (g : ℝ) (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : ℝ :=
  aeval g (poly f l)

theorem val_cons (g : ℝ) (f : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    val g f (v::l) = f v + g*val g f l := by simp [val,poly]

theorem difference (d g : ℝ) (l r : List (ℤ × ℤ)) (hl : l.length = r.length) :
    normReading d g l - normReading d g r =
    2*(Real.pi:ℂ)*I * (↑(val g Prod.fst l - val g Prod.fst r) +
      upperLog d * ↑(val g Prod.snd l - val g Prod.snd r)) := by
  induction l generalizing r with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp hl.symm
    subst r
    simp
  | cons v l ih =>
    cases r with
    | nil => simp at hl
    | cons w r =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [normReading,normReading,val_cons,val_cons,val_cons,val_cons]
      have h := ih r hl
      unfold addMark sheet
      push_cast at h ⊢
      linear_combination (g:ℂ)*h

theorem unroll (l r : List (ℤ × ℤ)) (hl : l.length = r.length)
    (hp : poly Prod.fst l = poly Prod.fst r)
    (hq : poly Prod.snd l = poly Prod.snd r) : l = r := by
  induction l generalizing r with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons v l ih =>
    cases r with
    | nil => simp at hl
    | cons w r =>
      have a := congrArg constantCoeff hp
      have b := congrArg constantCoeff hq
      simp [poly] at a b
      have e : v = w := Prod.ext a b
      subst w
      simp only [poly,add_right_inj] at hp hq
      exact congrArg (List.cons v) (ih r (Nat.succ.inj hl)
        (mul_left_cancel₀ (X_ne_zero (R:=ℤ)) hp) (mul_left_cancel₀ (X_ne_zero (R:=ℤ)) hq))

theorem timed {d g : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (hg : Transcendental ℤ g) (l r : List (ℤ × ℤ)) (hl : l.length = r.length)
    (e : trace d g l = trace d g r) : l = r := by
  rw [trace_eq hd he,trace_eq hd he] at e
  have ee : Complex.exp (upperLog d)*normReading d g l =
      Complex.exp (upperLog d)*normReading d g r := congrArg TrivSqZeroExt.snd e
  have eq := sub_eq_zero.mpr (mul_left_cancel₀ (Complex.exp_ne_zero _) ee)
  rw [difference d g l r hl] at eq
  have hc : 2*(Real.pi:ℂ)*I ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have h := (mul_eq_zero.mp eq).resolve_left hc
  have b := congrArg Complex.im h
  simp [upperLog] at b
  have b' : val g Prod.snd l - val g Prod.snd r = 0 := by
    apply mul_left_cancel₀ hd.1.ne'
    simpa using b
  rw [b'] at h
  have a : val g Prod.fst l = val g Prod.fst r := by simpa [sub_eq_zero] using h
  have inj (f : ℤ × ℤ → ℤ) (hf : val g f l = val g f r) : poly f l = poly f r := by
    apply sub_eq_zero.mp
    apply transcendental_iff.mp hg
    unfold val at hf
    rw [map_sub,hf,sub_self]
  exact unroll l r hl (inj _ a) (inj _ (sub_eq_zero.mp b'))

theorem at_fold {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    (l r : List (ℤ × ℤ)) (hl : l.length = r.length)
    (e : trace d (liouvilleNumber 10) l = trace d (liouvilleNumber 10) r) : l = r := by
  exact timed hd he (transcendental_liouvilleNumber (m:=10) (by decide)) l r hl e

end FieldTarget.DottieMemory
end
#print axioms FieldTarget.DottieMemory.product_one
#print axioms FieldTarget.DottieMemory.fold_collision
#print axioms FieldTarget.DottieMemory.opposite_order
#print axioms FieldTarget.DottieMemory.timed
#print axioms FieldTarget.DottieMemory.at_fold
