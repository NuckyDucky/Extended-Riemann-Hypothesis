-- Reassembled from the nine checked whole-cylinder sources named in returns.tsv.
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- From work/whole-cylinder/DepthRoots.lean

/-! Exact period of all compatible levels of a tower of cube roots.
The input is a third-power obstruction at the bottom over size Q. -/
namespace DepthRoots
open Function
variable {K : Type*} [Field K] {y z : K} {p Q a m : ℕ}

def turn (p : ℕ) (x : K) := x^p

theorem iter (p r : ℕ) (x : K) : (turn p)^[r] x = x^(p^r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [iterate_succ_apply',ih,turn,pow_succ,pow_mul]

theorem base_period (hQ : z^(p^3) = z) (hp : z^p ≠ z) (r : ℕ) :
    z^(p^r) = z ↔ 3 ∣ r := by
  have he : minimalPeriod (turn p) z = 3 :=
    minimalPeriod_eq_prime_iff.mpr ⟨(iter p 3 z).trans hQ,hp⟩
  rw [← iter,← he]
  exact isPeriodicPt_iff_minimalPeriod_dvd

theorem geom_quot (hQ : 1 < Q) (hd : 3 ∣ Q-1) (hm : m ≠ 0) :
    ∃ d : ℕ, Q^m-1 = (Q-1)*d ∧ d ≠ 0 ∧ multiplicity 3 d = multiplicity 3 m := by
  have hQ0 : ¬ 3 ∣ Q := by omega
  have hdvd : Q-1 ∣ Q^m-1 := by
    simpa only [pow_one] using (Nat.pow_sub_one_dvd_pow_sub_one_iff hQ).mpr (one_dvd m)
  obtain ⟨d,he⟩ := hdvd
  have h1 : Q^m-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hQ hm)
  have h2 : d ≠ 0 := by
    intro h
    rw [he,h,mul_zero] at h1
    contradiction
  refine ⟨d,he,h2,?_⟩
  have hu := Nat.multiplicity_pow_sub_pow (show Odd 3 from ⟨1,rfl⟩) hQ hd hQ0 hm
  rw [one_pow,he,Nat.multiplicity_mul (Nat.sub_ne_zero_of_lt hQ) h2] at hu
  exact Nat.add_left_cancel hu

theorem exact_order (hd : 3 ∣ Q-1) (h1 : (y^(3^a))^(Q-1) = 1)
    (h2 : (y^(3^a))^((Q-1)/3) ≠ 1) : orderOf (y^(Q-1)) = 3^a := by
  cases a with
  | zero =>
    simp only [pow_zero,pow_one] at h1
    rw [h1,orderOf_one,pow_zero]
  | succ a =>
    apply orderOf_eq_prime_pow
    · have hprod : (Q-1)*3^a = 3^(a+1)*((Q-1)/3) := by
        rw [pow_succ,mul_assoc,Nat.mul_div_cancel' hd,mul_comm]
      rwa [← pow_mul,hprod,pow_mul]
    · rwa [← pow_mul,mul_comm,pow_mul]

theorem all_extensions (hQ : 1 < Q) (hd : 3 ∣ Q-1)
    (h1 : (y^(3^a))^(Q-1) = 1) (h2 : (y^(3^a))^((Q-1)/3) ≠ 1) (m : ℕ) :
    y^(Q^m) = y ↔ 3^a ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity : 3^a ≠ 0),zero_pow (Nat.sub_ne_zero_of_lt hQ)] at h1
    exact zero_ne_one h1
  obtain ⟨d,he,h0,hv⟩ := geom_quot hQ hd hm
  have ht : Q^m = (Q-1)*d+1 := by
    rw [← he,Nat.sub_add_cancel (one_lt_pow₀ hQ hm).le]
  rw [ht,pow_succ,pow_mul,mul_eq_right₀ hy,← orderOf_dvd_iff_pow_eq_one,exact_order hd h1 h2,
    Nat.pow_dvd_iff_le_multiplicity (by decide) h0,hv,
    Nat.pow_dvd_iff_le_multiplicity (by decide) hm]

/-- A common base point z of period three can be recovered by raising y
to an integer power. The first noncube is a levels below y. -/
theorem complete_period (hQ : 1 < p^3) (hd : 3 ∣ p^3-1)
    (hz : z^(p^3) = z) (hp : z^p ≠ z) {k : ℕ} (hdown : y^k = z)
    (h1 : (y^(3^a))^(p^3-1) = 1) (h2 : (y^(3^a))^((p^3-1)/3) ≠ 1) (r : ℕ) :
    y^(p^r) = y ↔ 3^(a+1) ∣ r := by
  by_cases hr : 3 ∣ r
  · obtain ⟨m,rfl⟩ := hr
    rw [pow_mul,pow_succ' (3 : ℕ) a,Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
    exact all_extensions hQ hd h1 h2 m
  · refine iff_of_false (fun he => hr ((base_period hz hp r).mp ?_))
      (fun hb => hr (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero a)) hb))
    rw [← hdown,← pow_mul,mul_comm,pow_mul,he]

#print axioms iter
#print axioms base_period
#print axioms geom_quot
#print axioms exact_order
#print axioms all_extensions
#print axioms complete_period
end DepthRoots

-- From work/whole-cylinder/RootLifts.lean

/-! Short exact polynomial calculations in every field of the specified
characteristic. Each triple denotes a quadratic in a root of X³−3X²−23. -/
namespace RootLifts

variable {K : Type*} [Field K] {p : ℕ} {z : K}

def bottom (z : K) := z^3 = 3*z^2+23
def layer (a : ℕ) (y : K) := bottom (y^(3^a))

theorem derivative {x : K} (h : x^3 = x+1) : bottom (3*x^2-1) := by
  unfold bottom
  linear_combination (27*x^3-27*x+27) * h

theorem recover {x : K} (h : x^3 = x+1) : x*((3*x^2-1)-2) = 3 := by
  linear_combination 3*h

abbrev Poly := ℕ × ℕ × ℕ
def val (z : K) (v : Poly) : K := v.1 + (v.2.1 : K)*z + (v.2.2 : K)*z^2
def X : Poly := (0,1,0)
def one : Poly := (1,0,0)

def mul (p : ℕ) (u v : Poly) : Poly :=
  let (a,b,c) := u
  let (d,e,f) := v
  let r := b*f+c*e+3*c*f
  ((a*d+23*r)%p, (a*e+b*d+23*c*f)%p, (a*f+b*e+c*d+3*r)%p)

def plus1 (u : Poly) : Poly := (u.1+1,u.2)

theorem val_mul [CharP K p] (hz : bottom z) (u v : Poly) :
    val z (mul p u v) = val z u * val z v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp only [val,mul,← CharP.cast_eq_mod K p,Nat.cast_add,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  unfold bottom at hz
  linear_combination -((b:K)*f+(c:K)*e+(3+z)*c*f)*hz

theorem val_one (z : K) : val z one = 1 := by simp [val,one]
theorem val_X (z : K) : val z X = z := by simp [val,X]
theorem val_plus (z : K) (v : Poly) : val z (plus1 v) = val z v + 1 := by
  simp only [val,plus1,Nat.cast_add,Nat.cast_one]
  ac_rfl

def sqPow (p : ℕ) : ℕ → ℕ → Poly
  | 0, _ => one
  | n+1, j =>
    let a := sqPow p n (j/2)
    let b := mul p a a
    if j%2=0 then b else mul p b X

theorem val_sqPow [CharP K p] (hz : bottom z) (n j : ℕ) (hj : j < 2^n) :
    val z (sqPow p n j) = z^j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero] at hj
    rw [show j=0 by omega,sqPow,val_one,pow_zero]
  | succ n ih =>
    rw [pow_succ] at hj
    have h := ih (j/2) (by omega)
    rw [sqPow]
    dsimp only
    split
    · rw [val_mul hz,h,← pow_add,show j/2+j/2=j by omega]
    · rw [val_mul hz,val_mul hz,h,val_X,← pow_add,← pow_succ,show j/2+j/2+1=j by omega]

def px (p j : ℕ) := sqPow p 25 j

theorem val_px [CharP K p] (hz : bottom z) {j : ℕ} (hj : j < 2^25) :
    val z (px p j) = z^j := val_sqPow hz 25 j hj

theorem different [CharP K p] (hz : bottom z) (hp : p < 2^25) (v : Poly)
    (hc : mul p (px p p) v = plus1 (mul p X v)) : z^p ≠ z := by
  intro he
  have h := congrArg (val z) hc
  rw [val_mul hz,val_px hz hp,he,val_plus,val_mul hz,val_X] at h
  exact one_ne_zero (add_left_cancel (show z*val z v + 1 = z*val z v + 0 by rw [← h,add_zero]))

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem small139 [CharP K 139] (hz : bottom z) :
    z^139 ≠ z ∧ z^((139^3-1)/3 : ℕ) = 1 ∧ z^((139^3-1)/9 : ℕ) ≠ 1 := by
  refine ⟨different hz (by decide) (15,78,69) (by decide +kernel),?_,?_⟩
  · rw [← val_px (p:=139) hz (by decide),
       show px 139 ((139^3-1)/3) = one by decide +kernel,val_one]
  · rw [← val_px (p:=139) hz (by decide),
       show px 139 ((139^3-1)/9) = (96,0,0) by decide +kernel]
    simp only [val,Nat.cast_zero,zero_mul,add_zero]
    rw [← Nat.cast_one (R:=K),Ne,CharP.cast_eq_iff_mod_eq K 139]
    decide

theorem small277 [CharP K 277] (hz : bottom z) :
    z^277 ≠ z ∧ z^(277^3-1 : ℕ) = 1 ∧ z^((277^3-1)/3 : ℕ) ≠ 1 := by
  refine ⟨different hz (by decide) (69,202,145) (by decide +kernel),?_,?_⟩
  · rw [← val_px (p:=277) hz (by decide),
       show px 277 (277^3-1) = one by decide +kernel,val_one]
  · rw [← val_px (p:=277) hz (by decide),
       show px 277 ((277^3-1)/3) = (116,0,0) by decide +kernel]
    simp only [val,Nat.cast_zero,zero_mul,add_zero]
    rw [← Nat.cast_one (R:=K),Ne,CharP.cast_eq_iff_mod_eq K 277]
    decide

#print axioms derivative
#print axioms recover
#print axioms val_mul
#print axioms val_sqPow
#print axioms different
#print axioms small139
#print axioms small277
end RootLifts

-- From work/whole-cylinder/TowerVisits.lean

/-! The inner composition order on integer bases. A power of an odd
prime is the clock modulus. A nested exponent is the visit count. -/
namespace TowerVisits
variable {p b i j : ℕ} [Fact p.Prime]

def good (p b : ℕ) := 1 < b ∧ p ∣ b-1
def allowed (p : ℕ) (w : List ℕ) := ∀ b ∈ w, good p b

def read : List ℕ → ℕ → ℕ
  | [], n => n
  | a :: w, n => a ^ read w n

noncomputable def gain (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => multiplicity p (a-1) + gain p w

variable {w : List ℕ}

theorem read_append (w z : List ℕ) (n : ℕ) :
    read (w ++ z) n = read w (read z n) := by
  induction w <;> simp_all [read]

theorem no_factor (h : good p b) : ¬ p ∣ b := by
  have h1 := h.1
  have h2 := h.2
  intro hb
  have h3 := Nat.dvd_sub hb h2
  rw [show b-(b-1) = 1 by omega] at h3
  exact (Fact.out : p.Prime).not_dvd_one h3

omit [Fact p.Prime] in
theorem strict (h : allowed p w) (hij : i < j) : read w i < read w j := by
  induction w with
  | nil => exact hij
  | cons a w ih =>
    have ha := (h a (by simp)).1
    exact Nat.pow_lt_pow_right ha (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem one_letter (hp : Odd p) (h : good p b) (hij : i < j) :
    multiplicity p (b^j-b^i) = multiplicity p (b-1) + multiplicity p (j-i) := by
  have hb := h.1
  have hn : j-i ≠ 0 := by omega
  have h0 := no_factor h
  have hbp : b^i ≠ 0 := pow_ne_zero _ (by omega)
  have hd : b^(j-i)-1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ hb hn)
  have ht : b^j-b^i = b^i*(b^(j-i)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,← pow_add,Nat.add_sub_of_le hij.le]
  have hv : ¬ p ∣ b^i := fun hpi => h0 ((Fact.out : p.Prime).dvd_of_dvd_pow hpi)
  have he := Nat.multiplicity_pow_sub_pow hp hb h.2 h0 hn
  rw [one_pow] at he
  rw [ht,Nat.multiplicity_mul hbp hd,multiplicity_eq_zero_of_not_dvd hv,zero_add,he]

theorem word_gain (hp : Odd p) (h : allowed p w) (hij : i < j) :
    multiplicity p (read w j-read w i) = gain p w + multiplicity p (j-i) := by
  induction w with
  | nil => simp [read,gain]
  | cons a w ih =>
    have hw : allowed p w := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [read,read,gain,one_letter hp (h a (by simp)) (strict hw hij),ih hw,add_assoc]

theorem gain_length (h : allowed p w) : w.length ≤ gain p w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons a w ih =>
    have ha := h a (by simp)
    have hb := one_le_multiplicity_of_dvd (Nat.sub_ne_zero_of_lt ha.1) ha.2
    have hw := ih (fun b hh => h b (List.mem_cons_of_mem _ hh))
    rw [gain,List.length_cons]
    omega

theorem phase (hp : Odd p) (h : allowed p w) (hij : i < j) (a : ℕ) :
    read w i ≡ read w j [MOD p^a] ↔ a ≤ gain p w + multiplicity p (j-i) := by
  have he := strict h hij
  rw [Nat.modEq_iff_dvd' he.le,Nat.pow_dvd_iff_le_multiplicity
    (Fact.out : p.Prime).ne_one (Nat.sub_ne_zero_of_lt he),word_gain hp h hij]

theorem any_extension (hp : Odd p) (h : allowed p w) {z : List ℕ}
    (hz : allowed p z) (hne : z ≠ []) (a : ℕ) :
    read w 0 ≡ read (w ++ z) 0 [MOD p^a] ↔ a ≤ gain p w := by
  cases z with
  | nil => contradiction
  | cons b u =>
    have hb := hz b (by simp)
    have hbp : 0 < b := lt_trans (by decide) hb.1
    have h1 : 0 < read (b::u) 0 := pow_pos hbp _
    have h2 : ¬ p ∣ read (b::u) 0 := by
      rw [read]
      exact fun hh => no_factor hb ((Fact.out : p.Prime).dvd_of_dvd_pow hh)
    rw [read_append,phase hp h h1,Nat.sub_zero,multiplicity_eq_zero_of_not_dvd h2,add_zero]

#print axioms read_append
#print axioms strict
#print axioms one_letter
#print axioms word_gain
#print axioms gain_length
#print axioms phase
#print axioms any_extension
end TowerVisits

-- From work/whole-cylinder/TowerDepth.lean

/-! Height zero is zero. The first positive values are 1, b, b^b. -/
namespace TowerVisits

def height (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b ^ height b n

variable {p b n m : ℕ}

theorem repeat_read (b n : ℕ) : read (List.replicate n b) 0 = height b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,read,ih,height]

theorem repeat_good (hb : good p b) (n : ℕ) : allowed p (List.replicate n b) := by
  intro u hu
  rw [(List.mem_replicate.mp hu).2]
  exact hb

theorem repeat_gain (p b n : ℕ) :
    gain p (List.replicate n b) = n * multiplicity p (b-1) := by
  induction n with
  | zero => simp [gain]
  | succ n ih => rw [List.replicate_succ,gain,ih,Nat.succ_mul,add_comm]

theorem two_heights [Fact p.Prime] (hp : Odd p) (hb : good p b) (hn : n < m) (a : ℕ) :
    height b n ≡ height b m [MOD p^a] ↔ a ≤ n * multiplicity p (b-1) := by
  have hx : List.replicate (m-n) b ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp only [List.length_replicate,List.length_nil] at h
    omega
  have h := any_extension hp (repeat_good hb n) (repeat_good hb (m-n)) hx a
  rw [← List.replicate_add,Nat.add_sub_of_le hn.le,repeat_gain,repeat_read,repeat_read] at h
  exact h

theorem simple_gain (b : ℕ) (hb : 1 < b) (h3 : 3 ∣ b-1) (h9 : ¬9 ∣ b-1) :
    multiplicity 3 (b-1) = 1 := by
  have ha := one_le_multiplicity_of_dvd (Nat.sub_ne_zero_of_lt hb) h3
  have h2 : ¬ 3^2 ∣ b-1 := h9
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt hb)] at h2
  omega

theorem paired_depth (hn : n < m) (a : ℕ) :
    (height 277 n ≡ height 277 m [MOD 3^(a+1)] ↔ a+1 ≤ n) ∧
    (height 139 n ≡ height 139 m [MOD 3^(max 1 a)] ↔ max 1 a ≤ n) := by
  have ho : Odd 3 := ⟨1,rfl⟩
  rw [two_heights ho (show good 3 277 from ⟨by decide,by decide⟩) hn,
      two_heights ho (show good 3 139 from ⟨by decide,by decide⟩) hn,
      simple_gain 277 (by decide) (by decide) (by decide),
      simple_gain 139 (by decide) (by decide) (by decide),Nat.mul_one]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem ternary_height (n a : ℕ) :
    3^a ∣ height 3 (n+1) ↔ a ≤ height 3 n := by
  rw [height,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3 : ℕ))]

def returnsAt {A : Type*} (step : A → A) (x : A) (h : ℕ) : Prop :=
  ∀ i, step^[i] x = x ↔ h ∣ i

theorem two_visits {A : Type*} {step : A → A} {x : A} {h : ℕ}
    (hi : Function.Injective step) (hh : returnsAt step x h) {i j : ℕ} (he : i ≤ j) :
    step^[i] x = step^[j] x ↔ i ≡ j [MOD h] := by
  rw [Nat.modEq_iff_dvd' he,← hh (j-i)]
  have h1 : step^[j] x = step^[i] (step^[j-i] x) := by
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le he]
  rw [h1,(hi.iterate _).eq_iff,eq_comm]

theorem height_strict (hb : 1 < b) : StrictMono (height b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero => simp [height]
  | succ i ih => exact Nat.pow_lt_pow_right hb ih

theorem at_277 {A : Type*} {step : A → A} {x : A} {a : ℕ}
    (hi : Function.Injective step) (hh : returnsAt step x (3^(a+1))) (hn : n < m) :
    step^[height 277 n] x = step^[height 277 m] x ↔ a+1 ≤ n :=
  (two_visits hi hh ((height_strict (by decide : 1 < 277)) hn).le).trans (paired_depth hn a).1

theorem at_139 {A : Type*} {step : A → A} {x : A} {a : ℕ}
    (hi : Function.Injective step) (hh : returnsAt step x (3^(max 1 a))) (hn : n < m) :
    step^[height 139 n] x = step^[height 139 m] x ↔ max 1 a ≤ n :=
  (two_visits hi hh ((height_strict (by decide : 1 < 139)) hn).le).trans (paired_depth hn a).2

#print axioms repeat_read
#print axioms repeat_gain
#print axioms two_heights
#print axioms simple_gain
#print axioms paired_depth
#print axioms ternary_height
#print axioms two_visits
#print axioms height_strict
#print axioms at_277
#print axioms at_139
end TowerVisits

-- From work/whole-cylinder/Ternary.lean

/-! All principal ternary phases by three operations. The value x is a
visit count. The zero digit uses the cube of the unfinished value. -/
namespace ThreeLetters
open TowerVisits

abbrev Digit := Fin 3
abbrev Word (n : ℕ) := Fin n → Digit
def inside (x : ℕ) : Prop := x % 3 = 1

def act (i : Digit) (x : ℕ) : ℕ := if i = 0 then x^3 else if i = 1 then 139^x else 277^x
def eval : (n : ℕ) → Word n → ℕ → ℕ
  | 0, _, x => x
  | n+1, w, x => act (w 0) (eval n (fun j => w j.succ) x)

variable {x y n : ℕ}

theorem split_x (hx : inside x) : 1 + 3*(x/3) = x := by
  unfold inside at hx
  omega

theorem first (hx : inside x) (i : Digit) : act i x % 9 = 1 + 3*i.val := by
  have h0 : x ^ 3 % 9 = 1 := by
    rw [Nat.pow_mod]
    have h : x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 := by
      unfold inside at hx
      omega
    rcases h with h|h|h <;> rw [h]
  have h1 : 139^x ≡ 4 [MOD 9] := by
    rw [← split_x hx,pow_add,pow_mul]
    simpa only [pow_one,one_pow,mul_one] using
      (show 139^1 ≡ 4 [MOD 9] by decide).mul
        ((show 139^3 ≡ 1 [MOD 9] by decide).pow (x/3))
  have h2 : 277^x ≡ 7 [MOD 9] := by
    rw [← split_x hx,pow_add,pow_mul]
    simpa only [pow_one,one_pow,mul_one] using
      (show 277^1 ≡ 7 [MOD 9] by decide).mul
        ((show 277^3 ≡ 1 [MOD 9] by decide).pow (x/3))
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem keep (i : Digit) (hx : inside x) : inside (act i x) := by
  have ha := first hx i
  unfold inside
  omega

theorem pass (w : Word n) (hx : inside x) : inside (eval n w x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact keep _ (ih (fun j => w j.succ))

theorem cube_gain (hx : inside x) (hy : inside y) (hxy : x < y) :
    multiplicity 3 (y^3-x^3) = 1 + multiplicity 3 (y-x) := by
  have hd : 3 ∣ y-x := by unfold inside at hx hy; omega
  have hn : ¬ 3 ∣ y := by unfold inside at hy; omega
  have h := Nat.multiplicity_pow_sub_pow (show Odd 3 from ⟨1,rfl⟩) hxy hd hn (by decide : 3 ≠ 0)
  rw [h,Nat.Prime.multiplicity_self,add_comm]

theorem gain_exact (hx : inside x) (hy : inside y) (hxy : x < y) (i : Digit) :
    act i x < act i y ∧
    multiplicity 3 (act i y-act i x) = 1 + multiplicity 3 (y-x) := by
  have ho : Odd 3 := ⟨1,rfl⟩
  fin_cases i
  · exact ⟨Nat.pow_lt_pow_left hxy (by decide : 3 ≠ 0),cube_gain hx hy hxy⟩
  · have h := one_letter ho (show good 3 139 from ⟨by decide,by decide⟩) hxy
    rw [simple_gain 139 (by decide) (by decide) (by decide)] at h
    exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 139) hxy,h⟩
  · have h := one_letter ho (show good 3 277 from ⟨by decide,by decide⟩) hxy
    rw [simple_gain 277 (by decide) (by decide) (by decide)] at h
    exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 277) hxy,h⟩

theorem shift_lt (hx : inside x) (hy : inside y) (hxy : x < y) (i : Digit) (n : ℕ) :
    act i x ≡ act i y [MOD 3^(n+1)] ↔ x ≡ y [MOD 3^n] := by
  obtain ⟨hlt,he⟩ := gain_exact hx hy hxy i
  rw [Nat.modEq_iff_dvd' hlt.le,Nat.modEq_iff_dvd' hxy.le,
    Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt hlt),
    Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt hxy),he]
  omega

theorem shift (hx : inside x) (hy : inside y) (i : Digit) (n : ℕ) :
    act i x ≡ act i y [MOD 3^(n+1)] ↔ x ≡ y [MOD 3^n] := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact shift_lt hx hy h i n
  · exact iff_of_true Nat.ModEq.rfl Nat.ModEq.rfl
  · exact ⟨fun e => ((shift_lt hy hx h i n).mp e.symm).symm,
           fun e => ((shift_lt hy hx h i n).mpr e.symm).symm⟩

theorem read_first (hx : inside x) (hy : inside y) (i j : Digit)
    (e : act i x ≡ act j y [MOD 3^(n+1+1)]) : i = j := by
  have d : 9 ∣ 3^(n+1+1) := pow_dvd_pow 3 (by omega : 2 ≤ n+1+1)
  have he : act i x % 9 = act j y % 9 := e.of_dvd d
  rw [first hx,first hy] at he
  apply Fin.ext
  omega

theorem word_iff (hx : inside x) (hy : inside y) (u v : Word n) :
    eval n u x ≡ eval n v y [MOD 3^(n+1)] ↔ u = v := by
  induction n with
  | zero =>
    exact iff_of_true (show x % 3 = y % 3 from Eq.trans hx (Eq.symm hy)) (funext fun i => i.elim0)
  | succ n ih =>
    let a : Word n := fun i => u i.succ
    let b : Word n := fun i => v i.succ
    have ha := pass a hx
    have hb := pass b hy
    change act (u 0) (eval n a x) ≡ act (v 0) (eval n b y) [MOD 3^(n+1+1)] ↔ u = v
    constructor
    · intro h
      have h0 := read_first ha hb _ _ h
      rw [h0,shift ha hb,ih] at h
      exact funext (Fin.cases h0 (fun j => congrFun h j))
    · rintro rfl
      exact (shift ha hb _ _).mpr ((ih a b).mpr rfl)

def rank (n : ℕ) (x : ℕ) : Fin (3^n) :=
  ⟨x/3 % (3^n),Nat.mod_lt _ (pow_pos (by decide) _)⟩

theorem rank_iff (hx : inside x) (hy : inside y) (n : ℕ) :
    rank n x = rank n y ↔ x ≡ y [MOD 3^(n+1)] := by
  have h : rank n x = rank n y ↔ x/3 ≡ y/3 [MOD 3^n] := Fin.ext_iff
  rw [h,pow_succ',← Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)]
  constructor
  · intro h1
    have h2 := h1.add_left 1
    rwa [split_x hx,split_x hy] at h2
  · intro h1
    apply Nat.ModEq.add_left_cancel' 1
    rwa [split_x hx,split_x hy]

def encode (n : ℕ) (w : Word n) := rank n (eval n w 1)

theorem any_terminal (w : Word n) (hx : inside x) :
    rank n (eval n w x) = encode n w :=
  (rank_iff (pass w hx) (pass w (show inside 1 from rfl)) _).mpr ((word_iff hx (show inside 1 from rfl) w w).mpr rfl)

theorem complete (n : ℕ) : Function.Bijective (encode n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u v h
    exact (word_iff (x:=1) (y:=1) rfl rfl u v).mp
      ((rank_iff (pass u (show inside 1 from rfl)) (pass v (show inside 1 from rfl)) _).mp h)
  · simp [Word,Digit]

#print axioms first
#print axioms gain_exact
#print axioms shift
#print axioms read_first
#print axioms word_iff
#print axioms rank_iff
#print axioms any_terminal
#print axioms complete
end ThreeLetters

-- From work/whole-cylinder/FrobeniusTower.lean

/-! Tetration and the prime alphabet, specialized to the actual polynomial
roots. All quantifiers range over arbitrary fields in the given characteristic.
Existence in the splitting field is separate from this pointwise statement. -/
namespace FrobeniusTower
open DepthRoots RootLifts TowerVisits ThreeLetters Function

variable {K : Type*} [Field K] {a n m : ℕ} {y : K}

theorem period277 [CharP K 277] (hy : layer a y) :
    returnsAt (turn 277) y (3^(a+1)) := by
  obtain ⟨hp,hf,hc⟩ := small277 hy
  have hz : (y^(3^a))^(277^3 : ℕ) = y^(3^a) := by
    rw [show (277:ℕ)^3 = (277^3-1)+1 by decide,pow_succ,hf,one_mul]
  intro r
  rw [iter]
  exact complete_period (a:=a) (by decide : 1 < (277 : ℕ)^3) (by decide) hz hp rfl hf hc r

theorem period139 [CharP K 139] (hy : layer a y) :
    returnsAt (turn 139) y (3^(max 1 a)) := by
  obtain ⟨hp,hf,hc⟩ := small139 hy
  have hz : (y^(3^a))^(139^3 : ℕ) = y^(3^a) := by
    rw [show (139:ℕ)^3 = ((139^3-1)/3)*3+1 by decide,pow_succ,pow_mul,hf,one_pow,one_mul]
  intro r
  rw [iter]
  cases a with
  | zero =>
    simp only [pow_zero,pow_one] at hz hp
    exact base_period hz hp r
  | succ a =>
    have h1 : (y^(3^a))^(139^3-1 : ℕ) = 1 := by
      rw [← pow_mul,show (3:ℕ)^a * (139^3-1) = 3^(a+1)*((139^3-1)/3) by
        rw [pow_succ (3:ℕ) a,mul_assoc]
        exact congrArg (fun t => (3:ℕ)^a*t) (by decide), pow_mul]
      exact hf
    have h2 : (y^(3^a))^((139^3-1)/3 : ℕ) ≠ 1 := by
      rw [← pow_mul,show (3:ℕ)^a * ((139^3-1)/3) = 3^(a+1)*((139^3-1)/9) by
        rw [pow_succ (3:ℕ) a,mul_assoc]
        exact congrArg (fun t => (3:ℕ)^a*t) (by decide), pow_mul]
      exact hc
    rw [max_eq_right (by omega : 1 ≤ a+1)]
    exact complete_period (a:=a) (by decide : 1 < (139 : ℕ)^3) (by decide) hz hp rfl h1 h2 r

theorem turn_injective (p : ℕ) [Fact p.Prime] [CharP K p] :
    Injective (turn p (K:=K)) := frobenius_inj K p

theorem height277 [CharP K 277] (hy : layer a y) (hn : n < m) :
    y ^ (277 ^ height 277 n) = y ^ (277 ^ height 277 m) ↔ a+1 ≤ n := by
  let _ : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  rw [← iter,← iter]
  exact at_277 (turn_injective 277) (period277 hy) hn

theorem height139 [CharP K 139] (hy : layer a y) (hn : n < m) :
    y ^ (139 ^ height 139 n) = y ^ (139 ^ height 139 m) ↔ max 1 a ≤ n := by
  let _ : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  rw [← iter,← iter]
  exact at_139 (turn_injective 139) (period139 hy) hn

theorem orbit_eq {A : Type*} {step : A → A} {z : A} {h : ℕ}
    (hi : Injective step) (hh : returnsAt step z h) (i j : ℕ) :
    step^[i] z = step^[j] z ↔ i ≡ j [MOD h] := by
  rcases le_total i j with h1|h1
  · exact two_visits hi hh h1
  · rw [eq_comm,two_visits hi hh h1]
    exact ⟨fun e => e.symm,fun e => e.symm⟩

theorem read_phase {p : ℕ} [Fact p.Prime] [CharP K p]
    (hh : returnsAt (turn p) y (3^(n+1))) {x t : ℕ} (hx : inside x) (ht : inside t)
    (u v : Word n) :
    y ^ (p ^ eval n u x) = y ^ (p ^ eval n v t) ↔ u = v := by
  rw [← iter,← iter,orbit_eq (turn_injective p) hh]
  exact word_iff hx ht u v

theorem all_phases {p : ℕ} [Fact p.Prime] [CharP K p]
    (hh : returnsAt (turn p) y (3^(n+1))) {r : ℕ} (hr : inside r) :
    ∃! w : Word n, ∀ x, inside x → y ^ (p ^ eval n w x) = y ^ (p ^ r) := by
  obtain ⟨w,hw⟩ := (complete n).2 (rank n r)
  have h (x : ℕ) (hx : inside x) : y ^ (p ^ eval n w x) = y ^ (p ^ r) := by
    rw [← iter,← iter,orbit_eq (turn_injective p) hh]
    exact (rank_iff (pass w hx) hr n).mp ((any_terminal w hx).trans hw)
  refine ⟨w,h,fun v hv => ?_⟩
  exact (read_phase hh (x:=1) (t:=1) rfl rfl v w).mp
    ((hv 1 rfl).trans (h 1 rfl).symm)

theorem alphabet277 [CharP K 277] (hy : layer n y) {r : ℕ} (hr : inside r) :
    ∃! w : Word n, ∀ x, inside x → y ^ (277 ^ eval n w x) = y ^ (277 ^ r) := by
  let _ : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  exact all_phases (period277 hy) hr

theorem alphabet139 [CharP K 139] (hy : layer (n+1) y) {r : ℕ} (hr : inside r) :
    ∃! w : Word n, ∀ x, inside x → y ^ (139 ^ eval n w x) = y ^ (139 ^ r) := by
  let _ : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  have ht := period139 hy
  rw [max_eq_right (by omega : 1 ≤ n+1)] at ht
  exact all_phases ht hr

#print axioms period277
#print axioms period139
#print axioms height277
#print axioms height139
#print axioms read_phase
#print axioms all_phases
#print axioms alphabet277
#print axioms alphabet139
end FrobeniusTower

-- From work/whole-cylinder/LayerSize.lean

/-! Count all the geometric points, independently of their periods. -/
noncomputable section
namespace LayerSize
open Polynomial
variable (K : Type*) [Field K]

def seed : K[X] := X^3 - (C 3*X^2 + C 23)
def P (a : ℕ) : K[X] := (seed K).comp (X^(3^a : ℕ))

theorem degree_seed : (seed K).natDegree = 3 := by
  have h : (C (3:K)*X^2 + C 23).natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le ?_ (by simp)
    apply (natDegree_mul_le).trans
    simp
  rw [seed,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem degree (a : ℕ) : (P K a).natDegree = 3^(a+1) := by
  rw [P,natDegree_comp,degree_seed,natDegree_X_pow,pow_succ' 3 a]

theorem nonzero (a : ℕ) : P K a ≠ 0 := by
  intro h
  have hd := degree K a
  rw [h,natDegree_zero] at hd
  exact (pow_ne_zero _ (by decide : (3:ℕ) ≠ 0)) hd.symm

variable {K}

theorem value (a : ℕ) (y : K) :
    aeval y (P K a) = (y^(3^a : ℕ))^3 - (3*(y^(3^a : ℕ))^2+23) := by
  simp [P,seed]

theorem belongs (a : ℕ) (y : K) : y ∈ (P K a).rootSet K ↔ RootLifts.layer a y := by
  rw [mem_rootSet_of_ne (nonzero K a),value,sub_eq_zero]
  rfl

theorem velocity (a : ℕ) (y : K) :
    aeval y (derivative (P K a)) =
      (3:K)^a*y^((3:ℕ)^a-1) * (3*y^((3:ℕ)^a)*(y^((3:ℕ)^a)-2)) := by
  rw [P,derivative_comp,map_mul,aeval_comp,derivative_X_pow]
  simp only [seed,map_sub,map_add,derivative_C_mul,derivative_X_pow,derivative_C,
    map_mul, map_pow, map_zero, aeval_X, aeval_C,Algebra.algebraMap_self_apply,Nat.cast_pow]
  norm_num only [Nat.cast_ofNat,show (3:ℕ)-1=2 from rfl,show (2:ℕ)-1=1 from rfl]
  ring

theorem simple [IsAlgClosed K] (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0) (a : ℕ) :
    (P K a).Separable := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (P K a) (derivative (P K a))).mpr
  intro y
  by_cases he : aeval y (P K a) = 0
  · right
    rw [value,sub_eq_zero] at he
    have hz : y^((3:ℕ)^a) ≠ 0 := by
      intro hh
      rw [hh] at he
      exact h23 (by simpa using he.symm)
    have hy : y ≠ 0 := by
      intro hh
      exact hz (by rw [hh,zero_pow (by positivity : (3:ℕ)^a ≠ 0)])
    have ht : y^((3:ℕ)^a)-2 ≠ 0 := by
      intro hh
      rw [sub_eq_zero.mp hh] at he
      apply (pow_ne_zero 3 h3)
      linear_combination -he
    rw [velocity]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ hy))
      (mul_ne_zero (mul_ne_zero h3 hz) ht)
  · exact Or.inl he

theorem population [IsAlgClosed K] (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0) (a : ℕ) :
    Fintype.card ((P K a).rootSet K) = 3^(a+1) :=
  (card_rootSet_eq_natDegree (simple h3 h23 a) (IsAlgClosed.splits _)).trans (degree K a)

theorem exists_level [IsAlgClosed K] (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0) (a : ℕ) :
    ∃ y : K, RootLifts.layer a y := by
  have hp : 0 < Fintype.card ((P K a).rootSet K) := by
    rw [population h3 h23]
    positivity
  obtain ⟨⟨y,hy⟩⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨y,(belongs a y).mp hy⟩

#print axioms degree
#print axioms belongs
#print axioms velocity
#print axioms simple
#print axioms population
#print axioms exists_level
end LayerSize

-- From work/whole-cylinder/CompleteLevels.lean

/-! For every depth in the algebraic closure count the points of every
Frobenius visit. Independent parameters allow comparison of the two fields. -/
noncomputable section
namespace CompleteLevels
open RootLifts LayerSize FrobeniusTower DepthRoots ThreeLetters TowerVisits
open scoped Classical
variable {K L : Type*} [Field K] [Field L]
variable {a n m r : ℕ}

def fixed (K : Type*) [Field K] (p a r : ℕ) :=
  (Finset.univ.filter (fun y : (P K a).rootSet K => y.val ^ (p^r) = y.val)).card

theorem count [IsAlgClosed K] (h3 : (3:K) ≠ 0) (h23 : (23:K) ≠ 0)
    (p a r t : ℕ) (h : ∀ y : K, layer a y → returnsAt (turn p) y t) :
    fixed K p a r = if t ∣ r then 3^(a+1) else 0 := by
  have he (y : (P K a).rootSet K) : y.val ^ (p^r) = y.val ↔ t ∣ r := by
    rw [← iter]
    exact h y.val ((belongs a y.val).mp y.property) r
  unfold fixed
  by_cases ht : t ∣ r
  · simp [he,ht,population h3 h23]
  · simp [he,ht]

theorem nonzero3 (p : ℕ) [CharP K p] (h : ¬p ∣ 3) : (3:K) ≠ 0 := by
  simpa using (show (↑(3:ℕ) : K) ≠ 0 from (CharP.cast_eq_zero_iff K p 3).not.mpr h)

theorem nonzero23 (p : ℕ) [CharP K p] (h : ¬p ∣ 23) : (23:K) ≠ 0 := by
  simpa using (show (↑(23:ℕ) : K) ≠ 0 from (CharP.cast_eq_zero_iff K p 23).not.mpr h)

theorem visit277 (K : Type*) [Field K] [IsAlgClosed K] [CharP K 277] (a r : ℕ) :
    fixed K 277 a r = if 3^(a+1) ∣ r then 3^(a+1) else 0 :=
  count (nonzero3 277 (by decide)) (nonzero23 277 (by decide)) 277 a r (3^(a+1))
    (fun _ h => period277 h)

theorem visit139 (K : Type*) [Field K] [IsAlgClosed K] [CharP K 139] (a r : ℕ) :
    fixed K 139 a r = if 3^(max 1 a) ∣ r then 3^(a+1) else 0 :=
  count (nonzero3 139 (by decide)) (nonzero23 139 (by decide)) 139 a r (3^(max 1 a))
    (fun _ h => period139 h)

theorem compatible [CharP K 277] [CharP L 139] {y : K} {z : L}
    (hy : layer n y) (hz : layer (n+1) z) (hr : inside r) :
    ∃! w : Word n, ∀ x, inside x →
      y ^ (277 ^ eval n w x) = y ^ (277 ^ r) ∧
      z ^ (139 ^ eval n w x) = z ^ (139 ^ r) := by
  let _ : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  obtain ⟨w,hw⟩ := (complete n).2 (rank n r)
  have ht := period139 hz
  rw [max_eq_right (by omega : 1 ≤ n+1)] at ht
  have joint (x : ℕ) (hx : inside x) :
      y ^ (277 ^ eval n w x) = y ^ (277 ^ r) ∧
      z ^ (139 ^ eval n w x) = z ^ (139 ^ r) := by
    rw [← iter,← iter,← iter,← iter,orbit_eq (turn_injective 277) (period277 hy),
      orbit_eq (turn_injective 139) ht]
    have ha := (rank_iff (pass w hx) hr n).mp ((any_terminal w hx).trans hw)
    exact ⟨ha,ha⟩
  refine ⟨w,joint,fun v hv => ?_⟩
  exact (read_phase (period277 hy) (x:=1) (t:=1) rfl rfl v w).mp
    ((hv 1 rfl).1.trans (joint 1 rfl).1.symm)

#print axioms count
#print axioms visit277
#print axioms visit139
#print axioms compatible
end CompleteLevels

-- From work/whole-cylinder/DelayedWords.lean

/-! The ordinary return counts of all principal addresses vanish. Add a
reference delay to turn those same counts into a prefix comparison. -/
namespace DelayedWords
open CompleteLevels ThreeLetters
variable {d l x y : ℕ}

def agrees (u v : Word d) (l : ℕ) := ∀ i : Fin d, i.val < l → u i = v i

theorem drop (u v : Word (d+1)) (l : ℕ) :
    agrees u v (l+1) ↔ u 0 = v 0 ∧
      agrees (fun i : Fin d => u i.succ) (fun i => v i.succ) l := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _),fun i hi => h i.succ (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h0,ht⟩ i
    refine Fin.cases (fun _ => h0) (fun j hj => ht j (Nat.lt_of_succ_lt_succ hj)) i

theorem truncated (u v : Word d) (hx : inside x) (hy : inside y) (hl : l ≤ d) :
    eval d u x ≡ eval d v y [MOD 3^(l+1)] ↔ agrees u v l := by
  induction l generalizing d with
  | zero =>
    exact iff_of_true (show eval d u x % 3 = eval d v y % 3 from
      Eq.trans (pass u hx) (Eq.symm (pass v hy))) (fun _ h => False.elim (by omega))
  | succ l ih =>
    cases d with
    | zero => omega
    | succ d =>
      let a : Word d := fun i => u i.succ
      let b : Word d := fun i => v i.succ
      have ha := pass a hx
      have hb := pass b hy
      rw [drop]
      change act (u 0) (eval d a x) ≡ act (v 0) (eval d b y) [MOD 3^(l+1+1)] ↔
        u 0 = v 0 ∧ agrees a b l
      have he := ih a b (Nat.le_of_succ_le_succ hl)
      constructor
      · intro h
        have h0 := read_first ha hb _ _ h
        rw [h0,shift ha hb,he] at h
        exact ⟨h0,h⟩
      · rintro ⟨h0,h⟩
        rw [h0,shift ha hb,he]
        exact h

def delay (l : ℕ) (v : Word d) : ℕ :=
  3^(l+1) - (eval d v 1 % 3^(l+1))

theorem closes (l : ℕ) (v : Word d) : 3^(l+1) ∣ eval d v 1 + delay l v := by
  let q := eval d v 1
  let m := 3^(l+1)
  have ht : q % m ≤ m := (Nat.mod_lt _ (show 0 < m by unfold m; positivity)).le
  have he := Nat.mod_add_div q m
  change m ∣ q+(m-q%m)
  exact ⟨q/m+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩

theorem query (u v : Word d) (hx : inside x) (hl : l ≤ d) :
    3^(l+1) ∣ eval d u x + delay l v ↔ agrees u v l := by
  have hm := Nat.modEq_zero_iff_dvd.mpr (closes l v)
  rw [← truncated u v hx (show inside 1 from rfl) hl,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' _ (h.trans hm.symm),
    fun h => (h.add_right _).trans hm⟩

theorem invisible (u : Word d) (hx : inside x) (a : ℕ) (ha : 0 < a) :
    ¬ 3^a ∣ eval d u x := by
  have h := pass u hx
  intro he
  have ht : 3 ∣ eval d u x := dvd_trans (dvd_pow_self 3 ha.ne') he
  unfold inside at h
  omega

variable (K L : Type*) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [CharP K 277] [CharP L 139]

theorem blank (u : Word d) (hx : inside x) (a : ℕ) :
    fixed K 277 a (eval d u x) = 0 ∧ fixed L 139 a (eval d u x) = 0 := by
  rw [visit277,visit139,ite_eq_right (invisible u hx _ (by omega)),ite_eq_right (invisible u hx _ (by omega))]
  exact ⟨rfl,rfl⟩

open scoped Classical in
theorem delayed (u v : Word d) (hx : inside x) (hl : l ≤ d) :
    let r := eval d u x + delay l v
    fixed K 277 l r = (if agrees u v l then 3^(l+1) else 0) ∧
    fixed L 139 (l+1) r = (if agrees u v l then 3^(l+2) else 0) := by
  dsimp only
  rw [visit277,visit139,max_eq_right (by omega : 1 ≤ l+1)]
  by_cases h : agrees u v l
  · simp [(query u v hx hl).mpr h,h]
  · simp [mt (query u v hx hl).mp h,h]


theorem full_delay (u v : Word d) (hx : inside x) (hl : l ≤ d) :
    3^(l+1) ∣ eval d u x + delay d v ↔ agrees u v l := by
  have hd : 3^(l+1) ∣ 3^(d+1) := pow_dvd_pow 3 (Nat.succ_le_succ hl)
  have hm := Nat.modEq_zero_iff_dvd.mpr (dvd_trans hd (closes d v))
  rw [← truncated u v hx (show inside 1 from rfl) hl,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' _ (h.trans hm.symm),
    fun h => (h.add_right _).trans hm⟩

open scoped Classical in
theorem simultaneous (u v : Word d) (hx : inside x) (hl : l ≤ d) :
    let r := eval d u x + delay d v
    fixed K 277 l r = (if agrees u v l then 3^(l+1) else 0) ∧
    fixed L 139 (l+1) r = (if agrees u v l then 3^(l+2) else 0) := by
  dsimp only
  rw [visit277,visit139,max_eq_right (by omega : 1 ≤ l+1)]
  by_cases h : agrees u v l
  · simp [(full_delay u v hx hl).mpr h,h]
  · simp [mt (full_delay u v hx hl).mp h,h]

#print axioms simultaneous
#print axioms truncated
#print axioms closes
#print axioms query
#print axioms invisible
#print axioms blank
#print axioms delayed
end DelayedWords
