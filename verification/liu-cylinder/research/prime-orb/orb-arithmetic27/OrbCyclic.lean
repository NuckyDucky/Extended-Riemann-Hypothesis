import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace OrbDelay
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev F := ZMod 3
abbrev V := F × F × F
abbrev Rule := Fin 3 × Fin 3 × Fin 3

def evenTap (k : Fin 3) : ℕ := if k = 0 then 4 else 2
def oddTap (k : Fin 3) : ℕ := if k = 2 then 1 else 5

def g (i : ℕ) (k : Fin 3) (r : ℕ) : F :=
  (Nat.choose (2-i) r : F) - Nat.choose (2-i+evenTap k) r +
    Nat.choose (2-i+oddTap k) r

def dot (p : Rule) (r : ℕ) (x : V) : F :=
  g 0 p.1 r * x.1 + g 1 p.2.1 r * x.2.1 + g 2 p.2.2 r * x.2.2

def band (p : Rule) (j : ℕ) (x : V) : V :=
  (dot p (3*j) x, dot p (3*j+1) x, dot p (3*j+2) x)

theorem localCheck : ∀ p : Rule, ∀ x : V, band p 0 x = 0 →
    ∀ y : V, band p 1 x + band p 0 y = 0 → x = 0 := by
  decide +kernel

theorem band_sub (p : Rule) (j : ℕ) (x y : V) :
    band p j (x-y) = band p j x - band p j y := by
  apply Prod.ext
  · simp [band,dot]
    ring
  apply Prod.ext <;> simp [band,dot] <;> ring

def prev (x : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => x n

def block (p : Rule) (x : ℕ → V) (n : ℕ) : V :=
  band p 0 (x n) + band p 1 (prev x n) + band p 2 (prev (prev x) n)

theorem descend (p : Rule) (x y : ℕ → V) (m : ℕ)
    (eq : ∀ n < m+1, block p x n = block p y n) :
    ∀ n < m, x n = y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have b : prev x n = prev y n := by
      cases n with
      | zero => rfl
      | succ n => exact ih n (by omega) (by omega)
    have c : prev (prev x) n = prev (prev y) n := by
      match n with
      | 0 => rfl
      | 1 => rfl
      | l+2 => exact ih l (by omega) (by omega)
    have e := eq n (by omega)
    have h := eq (n+1) (by omega)
    unfold block at e h
    rw [b,c] at e
    change band p 0 (x (n+1)) + band p 1 (x n) + band p 2 (prev x n) =
        band p 0 (y (n+1)) + band p 1 (y n) + band p 2 (prev y n) at h
    rw [b] at h
    have e0 := add_right_cancel (add_right_cancel e)
    have e1 := add_right_cancel h
    apply sub_eq_zero.mp
    refine localCheck p _ ?_ (x (n+1)-y (n+1)) ?_
    · rw [band_sub,e0,sub_self]
    · rw [band_sub,band_sub,sub_add_sub_comm,add_comm (band p 1 (x n)),
        add_comm (band p 1 (y n)),e1,sub_self]

abbrev Series := ℕ → F
def pack (x y z : Series) (n : ℕ) : V := (x n,y n,z n)
def unpack (b : ℕ → V) (i : ℕ) : F :=
  let v := b (i/3)
  if i%3=0 then v.1 else if i%3=1 then v.2.1 else v.2.2

theorem extract (b c : ℕ → V) (m : ℕ)
    (eq : ∀ i < 3*m, unpack b i = unpack c i) :
    ∀ n < m, b n = c n := by
  intro n hn
  have e := eq (3*n) (by omega)
  have f := eq (3*n+1) (by omega)
  have g := eq (3*n+2) (by omega)
  simp only [unpack,show 3*n/3=n by omega,show (3*n+1)/3=n by omega,
    show (3*n+2)/3=n by omega,show 3*n%3=0 by omega,show (3*n+1)%3=1 by omega,
    show (3*n+2)%3=2 by omega] at e f g
  simp at e f g
  exact Prod.ext e (Prod.ext f g)

abbrev Path := List (Fin 3)
abbrev Policy := Path → Rule
abbrev Source := Path → Rule × V

def encoded (p : Policy) (x : Source) (q : Path) : ℕ → Series
  | 0 => fun n => dot (x q).1 n (x q).2
  | d+1 => unpack (block (p q) (pack
      (encoded p x (q ++ [0]) d) (encoded p x (q ++ [1]) d)
      (encoded p x (q ++ [2]) d)))

def need : ℕ → ℕ
  | 0 => 1
  | d+1 => 3*(need d+1)

def mass (x : Source) (q : Path) : F :=
  (x q).2.1 + (x q).2.2.1 + (x q).2.2.2

theorem constant (p : Policy) (x : Source) (q : Path) :
    encoded p x q 0 0 = mass x q := by
  simp [encoded,mass,dot,g]

theorem delay (p : Policy) (x y : Source) (d : ℕ) (q : Path)
    (eq : ∀ i < need d, encoded p x q d i = encoded p y q d i)
    (s : Path) (len : s.length = d) : mass x (q ++ s) = mass y (q ++ s) := by
  induction d generalizing q s with
  | zero =>
    have h := eq 0 (by simp [need])
    rw [constant,constant] at h
    simp [List.eq_nil_of_length_eq_zero len,h]
  | succ d ih =>
    let chunk := fun z : Source => pack
      (encoded p z (q ++ [0]) d) (encoded p z (q ++ [1]) d)
      (encoded p z (q ++ [2]) d)
    have e : ∀ i < 3*(need d+1),
        unpack (block (p q) (chunk x)) i = unpack (block (p q) (chunk y)) i := eq
    have h := descend (p q) (chunk x) (chunk y) (need d) (extract _ _ _ e)
    cases s with
    | nil => simp at len
    | cons a t =>
      have ht : t.length = d := by simpa using len
      rw [show q ++ a :: t = (q ++ [a]) ++ t by simp]
      apply ih (q ++ [a]) _ t ht
      intro i hi
      have z := h i hi
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
      · exact congrArg Prod.fst z
      · exact congrArg (fun v : V => v.2.1) z
      · exact congrArg (fun v : V => v.2.2) z

theorem exact_need (d : ℕ) : 2 * need d + 3 = 5 * 3^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [need,pow_succ]; omega

theorem available (d : ℕ) : need d ≤ 3^(d+1) := by
  have h := exact_need d
  rw [pow_succ]
  omega

theorem allRules (p : Policy) (x y : Source) (d : ℕ)
    (eq : ∀ i < need d, encoded p x [] d i = encoded p y [] d i)
    (s : Path) (len : s.length = d) : mass x s = mass y s :=
  delay p x y d [] eq s len

#print axioms available
#print axioms allRules
#print axioms localCheck
#print axioms descend
#print axioms delay
end OrbDelay


namespace OrbDelay
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
abbrev Input := Path → V
def rule (z : Bool) : Rule := if z then (0,2,1) else (0,1,2)
def terminal (z : Bool) (v : V) : Prop :=
  if z then v.2.1 = -v.1 ∧ v.2.2 = 0 else v.2.1 = v.1 ∧ v.2.2 = v.1
instance (z : Bool) (v : V) : Decidable (terminal z v) := by
  unfold terminal
  split <;> infer_instance
def child (x : Input) (i : Fin 3) : Input := fun q => x (i::q)
def signal : ℕ → Bool → Input → Series
  | 0,z,x => fun n => dot (rule z) n (x [])
  | d+1,z,x => unpack (block (rule z) (pack
      (signal d z (child x 0)) (signal d false (child x 1))
      (signal d false (child x 2))))
def chunks (d : ℕ) (z : Bool) (x : Input) := pack
    (signal d z (child x 0)) (signal d false (child x 1))
    (signal d false (child x 2))
def Agree {α : Type} (n : ℕ) (x y : ℕ → α) := ∀ i < n, x i = y i
theorem prevEq {x y : ℕ → V} {n : ℕ} (e : Agree n x y) :
    prev x n = prev y n ∧ prev (prev x) n = prev (prev y) n := by
  match n with
  | 0 => exact ⟨rfl,rfl⟩
  | 1 => exact ⟨e 0 (by omega),rfl⟩
  | k+2 => exact ⟨e (k+1) (by omega),e k (by omega)⟩
theorem lastBand {x y : ℕ → V} {n : ℕ} {p : Rule}
    (e : Agree n x y) (h : block p x n = block p y n) :
    band p 0 (x n-y n) = 0 := by
  obtain ⟨b,c⟩ := prevEq e
  unfold block at h
  rw [b,c] at h
  rw [band_sub,add_right_cancel (add_right_cancel h),sub_self]
theorem upAgree (p : Rule) {x y : ℕ → V} {m : ℕ} (h : Agree m x y) :
    Agree (3*m) (unpack (block p x)) (unpack (block p y)) := by
  intro i hi
  have lt : i/3 < m := by omega
  obtain ⟨b,c⟩ := prevEq (n:=i/3) (x:=x) (y:=y) (fun j hj => h j (by omega))
  have e : block p x (i/3) = block p y (i/3) := by
    unfold block
    rw [h _ lt,b,c]
  simp only [unpack,e]
theorem baseTail : ∀ u : V, (band (rule false) 0 u).1 = 0 →
    (band (rule false) 0 u).2.2 = -(band (rule false) 0 u).2.1 := by decide +kernel
theorem posTest : ∀ u : V, band (rule false) 0 u = 0 →
    (band (rule false) 0 (-u) + band (rule false) 1 u).1 = 0 → u=0 := by decide +kernel
theorem tailTest : ∀ z : Bool, ∀ u : V, band (rule z) 0 u = 0 →
    u.2.1=0 → u.2.2=0 → u=0 := by decide +kernel
theorem baseTest : ∀ z : Bool, ∀ u : V, band (rule z) 0 u = 0 ↔ terminal z u := by
  decide +kernel
theorem posStep {x y : ℕ → V} {m : ℕ}
    (e : Agree m x y)
    (b : block (rule false) x m = block (rule false) y m)
    (c : (block (rule false) x (m+1)).1 = (block (rule false) y (m+1)).1)
    (t : x (m+1)-y (m+1) = -(x m-y m)) :
    Agree (m+2) x y := by
  have u := lastBand e b
  have w : (band (rule false) 0 (x (m+1)-y (m+1)) +
            band (rule false) 1 (x m-y m)).1 = 0 := by
    change (band (rule false) 0 (x (m+1)) + band (rule false) 1 (x m) +
        band (rule false) 2 (prev x m)).1 =
        (band (rule false) 0 (y (m+1)) + band (rule false) 1 (y m) +
        band (rule false) 2 (prev y m)).1 at c
    rw [(prevEq e).1] at c
    simp only [Prod.fst_add,add_left_inj] at c
    rw [band_sub,band_sub,sub_add_sub_comm]
    simp only [Prod.fst_sub,Prod.fst_add,c,sub_self]
  rw [t] at w
  have h := posTest _ u w
  rw [h,neg_zero] at t
  intro i hi
  rcases (show i<m ∨ i=m ∨ i=m+1 by omega) with l|rfl|rfl
  · exact e i l
  · exact sub_eq_zero.mp h
  · exact sub_eq_zero.mp t


theorem relTail (d : ℕ) (x y : Input) (m : ℕ) (hm : 3^(d+1)=m+2)
    (h : Agree m (signal d false x) (signal d false y)) :
    signal d false x (m+1) - signal d false y (m+1) =
    -(signal d false x m - signal d false y m) := by
  induction d generalizing x y m with
  | zero =>
    norm_num at hm
    subst m
    have e := h 0 (by decide)
    have b : (band (rule false) 0 (x [] - y [])).1 = 0 := by
      rw [band_sub]
      exact sub_eq_zero.mpr e
    have c := baseTail _ b
    rw [band_sub] at c
    exact c
  | succ d ih =>
    let n := 3^(d+1)-2
    have hn : 3^(d+1)=n+2 := by
      have f : 0 < (3:ℕ)^d := Nat.pow_pos (by decide)
      unfold n
      rw [pow_succ]
      omega
    rw [pow_succ] at hm
    let a := chunks d false x
    let b := chunks d false y
    have ha : Agree m (unpack (block (rule false) a))
        (unpack (block (rule false) b)) := h
    have c := extract (block (rule false) a) (block (rule false) b) (n+1)
      (fun i hi => ha i (by omega))
    have e := descend _ _ _ n c
    have t : a (n+1)-b (n+1) = -(a n-b n) := by
      apply Prod.ext
      · exact ih _ _ n hn (fun j hj => congrArg Prod.fst (e j hj))
      apply Prod.ext
      · exact ih _ _ n hn (fun j hj => congrArg (fun v : V => v.2.1) (e j hj))
      · exact ih _ _ n hn (fun j hj => congrArg (fun v : V => v.2.2) (e j hj))
    have f := ha (3*(n+1)) (by omega)
    simp only [unpack,show 3*(n+1)/3=n+1 by omega,
      show 3*(n+1)%3=0 by omega,ite_true] at f
    have r := upAgree (rule false) (posStep (m:=n) (x:=a) (y:=b) e (c n (by omega)) f t)
    have r' : Agree (3*(n+2)) (signal (d+1) false x) (signal (d+1) false y) := r
    rw [r' m (by omega),r' (m+1) (by omega),sub_self,sub_self,neg_zero]



theorem fullStep (d : ℕ) (z : Bool) (x y : Input)
    (h : Agree (3^(d+1+1)) (signal (d+1) z x) (signal (d+1) z y)) :
    Agree (3^(d+1)) (chunks d z x) (chunks d z y) := by
  let m := 3^(d+1)-2
  have hm : 3^(d+1)=m+2 := by
    have f : 0 < (3:ℕ)^d := Nat.pow_pos (by decide)
    unfold m
    rw [pow_succ]
    omega
  rw [pow_succ,Nat.mul_comm,hm] at h
  let a := chunks d z x
  let b := chunks d z y
  have c := extract (block (rule z) a) (block (rule z) b) (m+2) h
  have e := descend _ _ _ (m+1) c
  have hx : a (m+1) - b (m+1) = 0 := by
    apply tailTest z _ (lastBand (x:=a) (y:=b) (n:=m+1) e (c _ (by omega)))
    · have u := relTail d (child x 1) (child y 1) m hm
        (fun j hj => congrArg (fun v : V => v.2.1) (e j (by omega)))
      have w : signal d false (child x 1) m = signal d false (child y 1) m :=
        congrArg (fun v : V => v.2.1) (e m (by omega))
      rw [w,sub_self,neg_zero] at u
      exact u
    · have u := relTail d (child x 2) (child y 2) m hm
        (fun j hj => congrArg (fun v : V => v.2.2) (e j (by omega)))
      have w : signal d false (child x 2) m = signal d false (child y 2) m :=
        congrArg (fun v : V => v.2.2) (e m (by omega))
      rw [w,sub_self,neg_zero] at u
      exact u
  intro i hi
  by_cases lt : i<m+1
  · exact e i lt
  rw [show i=m+1 by omega]
  exact sub_eq_zero.mp hx

theorem baseKernel (z : Bool) (x y : Input) :
    Agree 3 (signal 0 z x) (signal 0 z y) ↔ terminal z (x []-y []) := by
  rw [← baseTest,band_sub,sub_eq_zero]
  constructor
  · intro h
    exact Prod.ext (h 0 (by decide)) (Prod.ext (h 1 (by decide)) (h 2 (by decide)))
  intro e i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact congrArg Prod.fst e
  · exact congrArg (fun v : V => v.2.1) e
  · exact congrArg (fun v : V => v.2.2) e

theorem kernel (d : ℕ) (z : Bool) (x y : Input) :
    (∀ i < 3^(d+1), signal d z x i = signal d z y i) ↔
    ∀ s : Path, s.length = d → terminal (z && s.all (· == 0)) (x s - y s) := by
  induction d generalizing z x y with
  | zero =>
    constructor
    · intro h s hs
      rw [List.eq_nil_of_length_eq_zero hs]
      simpa using (baseKernel z x y).mp h
    intro h
    apply (baseKernel z x y).mpr
    simpa using h [] rfl
  | succ d ih =>
    constructor
    · intro h s hs
      have E := fullStep d z x y h
      cases s with
      | nil => simp at hs
      | cons i s =>
        have ht : s.length = d := by simpa using hs
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
        · have e := (ih z (child x 0) (child y 0)).mp
            (fun j hj => congrArg Prod.fst (E j hj)) s ht
          simpa [child] using e
        · have e := (ih false (child x 1) (child y 1)).mp
            (fun j hj => congrArg (fun v : V => v.2.1) (E j hj)) s ht
          simpa [child] using e
        · have e := (ih false (child x 2) (child y 2)).mp
            (fun j hj => congrArg (fun v : V => v.2.2) (E j hj)) s ht
          simpa [child] using e
    intro h
    have H (i : Fin 3) (s : Path) (hs : s.length=d) := h (i::s) (by simp [hs])
    have a := (ih z (child x 0) (child y 0)).mpr
      (fun s hs => by simpa [child] using H 0 s hs)
    have b := (ih false (child x 1) (child y 1)).mpr
      (fun s hs => by simpa [child] using H 1 s hs)
    have c := (ih false (child x 2) (child y 2)).mpr
      (fun s hs => by simpa [child] using H 2 s hs)
    rw [pow_succ,Nat.mul_comm]
    refine upAgree (rule z) (x:=chunks d z x) (y:=chunks d z y) ?_
    intro j hj
    exact Prod.ext (a j hj) (Prod.ext (b j hj) (c j hj))

#print axioms posStep
#print axioms relTail
#print axioms fullStep
#print axioms kernel
end OrbDelay


namespace OrbDelay.Shear
variable {H : ℕ} [NeZero H]
abbrev Board (H : ℕ) := ZMod H → V
def push (w : Board H) : Board H := fun j =>
  ((w (j-1)).2.2, (w j).1, (w j).2.1)
def pull (w : Board H) : Board H := fun j =>
  ((w j).2.1, (w j).2.2, (w (j+1)).1)

omit [NeZero H] in
theorem reversible (w : Board H) : pull (push w) = w ∧ push (pull w) = w := by
  constructor <;> funext j <;> simp [push,pull]

def Line (z : Bool) (v : V) : Prop :=
  if z then v.2.1 = -v.1 ∧ v.2.2 = 0 else v.2.1 = v.1 ∧ v.2.2 = v.1

def Lines (w : Board H) : Prop := ∀ j, Line (decide (j = 0)) (w j)

def checkRow (w : Board H) (j : ZMod H) : F :=
  if j = 0 then (w j).2.2 else (w j).2.1 - (w j).1

omit [NeZero H] in
theorem extracted (w : Board H) (hw : Lines w) : ∀ j, checkRow w j = 0 := by
  intro j
  have e := hw j
  by_cases h : j = 0
  · subst j
    simp [Line] at e
    simpa [checkRow] using e.2
  · simp [Line,h] at e
    simp [checkRow,h,e.1]

theorem minimal (w : Board H) (hw : Lines w)
    (second : ∀ j, checkRow (push w) j = 0) : w = 0 := by
  have pin : (w 0).2.1 = 0 := by simpa [checkRow,push] using second 0
  have e0 := hw 0
  simp [Line] at e0
  have base : w 0 = 0 := by
    have a : (w 0).1 = 0 := neg_eq_zero.mp (e0.1.symm.trans pin)
    change ((w 0).1,(w 0).2.1,(w 0).2.2) = ((0:F),0,0)
    rw [a,pin,e0.2]
  have step (j : ZMod H) (hj : j ≠ 0) (hp : w (j-1) = 0) : w j = 0 := by
    have e := hw j
    have s := second j
    simp [Line,hj] at e
    simp [checkRow,push,hj,hp] at s
    change ((w j).1,(w j).2.1,(w j).2.2) = ((0:F),0,0)
    rw [e.1,e.2,s]
  have along (n : ℕ) : w (n : ZMod H) = 0 := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      by_cases h : ((n+1 : ℕ) : ZMod H) = 0
      · rw [h,base]
      apply step _ h
      rw [Nat.cast_succ,add_sub_cancel_right,ih]
  funext j
  simpa using along j.val

theorem two (w : Board H) (a : Lines w) (b : Lines (push w)) : w = 0 :=
  minimal w a (extracted _ b)

def low : Path → ℕ
  | [] => 0
  | i::s => i.val + 3*low s

def digits : ℕ → ℕ → Path
  | 0,_ => []
  | d+1,j => ⟨j%3,by omega⟩ :: digits d (j/3)

theorem length_digits (d j : ℕ) : (digits d j).length = d := by
  induction d generalizing j <;> simp_all [digits]

theorem low_digits (d j : ℕ) (hj : j < 3^d) : low (digits d j) = j := by
  induction d generalizing j with
  | zero => simp at hj; simp [digits,low,hj]
  | succ d ih =>
    rw [pow_succ] at hj
    rw [digits,low,ih _ (by omega)]
    exact Nat.mod_add_div _ _

theorem digits_low (s : Path) : digits s.length (low s) = s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.length_cons,low,digits,show (i.val+3*low s)/3 = low s by omega,ih]
    exact congrArg (fun x => x::s) (Fin.ext (by simp))

theorem low_bound (s : Path) : low s < 3^s.length := by
  induction s with
  | nil => decide
  | cons i s ih => rw [low,List.length_cons,pow_succ]; omega

theorem special (s : Path) : s.all (· == 0) = decide (low s = 0) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    apply Bool.eq_iff_iff.mpr
    simp [ih,low]

def slot (w : Board H) (i : ℕ) : F :=
  let v := w (↑(i / 3 : ℕ))
  if i%3=0 then v.1 else if i%3=1 then v.2.1 else v.2.2

omit [NeZero H] in
theorem cyclic (w : Board H) (i : ℕ) : slot (push w) (i+1) = slot w i := by
  unfold slot
  by_cases h : i%3 = 2
  · simp [push,h,show (i+1)%3=0 by omega,show (i+1)/3=i/3+1 by omega]
  · simp only [push,show (i+1)/3=i/3 by omega]
    split_ifs <;> first | rfl | omega

omit [NeZero H] in
theorem wrap (w : Board H) (i : ℕ) : slot w (i+3*H) = slot w i := by
  simp [slot,Nat.add_mul_div_left]

def board (d : ℕ) (x : Path → V) : Board (3^d) := fun j => x (digits d j.val)
def paths (d : ℕ) (w : Board (3^d)) : Path → V := fun s => w (low s)

theorem board_paths (d : ℕ) (w : Board (3^d)) : board d (paths d w) = w := by
  funext j
  simp [board,paths,low_digits d j.val (ZMod.val_lt j)]

theorem paths_board (d : ℕ) (x : Path → V) (s : Path) (hs : s.length = d) :
    paths d (board d x) s = x s := by
  subst d
  unfold paths board
  rw [ZMod.val_natCast_of_lt (low_bound s),digits_low]

theorem flag (d : ℕ) (j : ZMod (3^d)) :
    (digits d j.val).all (· == 0) = decide (j = 0) := by
  rw [special,low_digits _ _ (ZMod.val_lt j)]
  simp

def readdress (d : ℕ) (x : Path → V) := paths d (push (board d x))

theorem change (d : ℕ) (x y : Path → V) :
    board d (readdress d x) - board d (readdress d y) = push (board d x - board d y) := by
  rw [readdress,readdress,board_paths,board_paths]
  rfl

theorem zero_rows {d : ℕ} (x y : Path → V)
    (h : ∀ s : Path, s.length = d → Line (true && s.all (· == 0)) (x s - y s)) :
    Lines (board d x - board d y) := by
  intro j
  have e := h _ (length_digits d j.val)
  rw [flag,Bool.true_and] at e
  exact e

theorem rows_recover {d : ℕ} (x y : Path → V)
    (h : Lines (board d x - board d y))
    (g : ∀ j, checkRow (push (board d x - board d y)) j = 0) :
    ∀ s : Path, s.length = d → x s = y s := by
  have e := sub_eq_zero.mp (minimal _ h g)
  intro s hs
  rw [← paths_board d x s hs, ← paths_board d y s hs,e]

def sees (d : ℕ) (z : Bool) (x y : Input) :=
  Agree (3^(d+1)) (signal d z x) (signal d z y)

theorem first_lines (d : ℕ) (x y : Input) (h : sees d true x y) :
    Lines (board d x - board d y) :=
  zero_rows x y ((kernel d true x y).mp h)

theorem two_frames (d : ℕ) (x y : Input) (h : sees d true x y)
    (g : sees d true (readdress d x) (readdress d y)) :
    ∀ s : Path, s.length = d → x s = y s := by
  apply rows_recover x y (first_lines d x y h)
  rw [← change]
  exact extracted _ (first_lines _ _ _ g)

def recolor (d : ℕ) (v : ZMod (3^d) × Fin 3 → F) : Input := paths d
  (fun j => (v (j,0), v (j,1), v (j,2)))

theorem uniform (d : ℕ) (p : Equiv.Perm (ZMod (3^d) × Fin 3)) :
    sees d false (recolor d ((fun _ => (1 : F)) ∘ p))
      (recolor d ((fun _ => (0 : F)) ∘ p)) ∧
    ∀ s : Path, recolor d ((fun _ => (1 : F)) ∘ p) s ≠
      recolor d ((fun _ => (0 : F)) ∘ p) s := by
  constructor
  · apply (kernel _ _ _ _).mpr
    intro s _
    simp [recolor,paths,terminal]
  · intro s
    simp [recolor,paths]

#print axioms cyclic
#print axioms wrap
#print axioms minimal
#print axioms rows_recover
#print axioms two_frames
#print axioms uniform
#print axioms reversible
#print axioms two
#print axioms digits_low
end OrbDelay.Shear



namespace OrbTriangle

theorem injective (N : ℕ) : Function.Injective
    (fun R : Fin N → ZMod 3 => fun k : Fin N => ∑ i : Fin N, R i * (Nat.choose i.val k.val : ZMod 3)) := by
  intro x y h
  have aux (n : ℕ) (k : Fin N) (hk : N-k.val=n) : x k = y k := by
    induction n using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      have e := sub_eq_zero.mpr (congrFun h k)
      dsimp only at e
      rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k] at e
      · simpa using sub_eq_zero.mp e
      · intro i _ ne
        by_cases hi : i.val < k.val
        · simp [Nat.choose_eq_zero_of_lt hi]
        · have g : N-i.val < n := by omega
          rw [ih _ g i rfl,sub_self]
      · simp
  funext i
  exact aux _ i rfl

#print axioms injective
end OrbTriangle



namespace OrbDelay.Cyclic
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def C (t k : ℕ) : F := ↑(t.choose k)

theorem luc (m k : ℕ) : C m k = C (m%3) (k%3) * C (m/3) (k/3) := by
  unfold C
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem periodic (d m k : ℕ) (h : k < 3^d) : C (m%3^d) k = C m k := by
  induction d generalizing m k with
  | zero =>
    have hk : k = 0 := by simpa using h
    simp [hk,C]
  | succ d ih =>
    rw [pow_succ'] at h ⊢
    rw [luc (m%(3*3^d)),luc m k,Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _),
      Nat.mod_mul_right_div_self,ih (m/3) (k/3) (by omega)]

def lag (m n : ℕ) := if n=0 then (0:F) else C m (n-1)
def lag2 (m n : ℕ) := if n<2 then (0:F) else C m (n-2)

theorem small (a m n : ℕ) (ha : a < 3) :
    C (a+m) n = C a 0 * C m n + C a 1 * lag m n + C a 2 * lag2 m n := by
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl
  · simp [C]
  · cases n <;> simp [lag,C,Nat.add_comm 1 m,Nat.choose_succ_succ,add_comm]
  · match n with
    | 0 => simp [C,lag,lag2]
    | 1 => simp [C,lag,lag2,add_comm]
    | n+2 =>
      rw [Nat.add_comm 2 m]
      simp [C,lag,lag2,Nat.choose_succ_succ]
      ring

theorem bin (t m n r : ℕ) (ht : t < 9) (hr : r < 3) :
    C (t + 3*m) (3*n+r) =
      C t r * C m n + C t (3+r) * lag m n + C t (6+r) * lag2 m n := by
  rw [luc (t+3*m),luc t r,luc t (3+r),luc t (6+r)]
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<3)]
  rw [show (3*n+r)%3=r by omega,show (3*n+r)/3=n by omega,
    show (3+r)%3=r by omega, show (6+r)%3=r by omega,
    show (3+r)/3=1 by omega,show (6+r)/3=2 by omega,
    Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr,small _ _ _ (by omega)]
  ring

theorem tap (i : ℕ) (k : Fin 3) (m n r : ℕ) (hr : r < 3) :
    C (2-i + 3*m) (3*n+r) - C (2-i+evenTap k + 3*m) (3*n+r) +
      C (2-i+oddTap k + 3*m) (3*n+r) =
      g i k r * C m n + g i k (3+r) * lag m n + g i k (6+r) * lag2 m n := by
  rw [bin _ _ _ _ (by omega) hr,bin _ _ _ _ (by unfold evenTap; split <;> omega) hr,
    bin _ _ _ _ (by unfold oddTap; split <;> omega) hr]
  unfold C g
  ring

abbrev Test := ℕ → F
abbrev Weight := Test →ₗ[F] F

def single (v : F) : Weight where
  toFun f := v * f 0
  map_add' f g := by simp [mul_add]
  map_smul' a f := by simp; ring

def feed (i : ℕ) (k : Fin 3) : Test →ₗ[F] Test where
  toFun f := fun m => f (2-i+3*m) - f (2-i+evenTap k+3*m) + f (2-i+oddTap k+3*m)
  map_add' f g := by funext m; simp; ring
  map_smul' a f := by funext m; simp; ring

def node (p : Rule) (X Y Z : Weight) : Weight :=
  X.comp (feed 0 p.1) + Y.comp (feed 1 p.2.1) + Z.comp (feed 2 p.2.2)

def pulse : ℕ → Bool → Input → Weight
  | 0,z,x => node (rule z) (single (x []).1) (single (x []).2.1) (single (x []).2.2)
  | d+1,z,x => node (rule z) (pulse d z (child x 0)) (pulse d false (child x 1))
      (pulse d false (child x 2))

def basis (k : ℕ) : Test := fun m => C m k
def mom (X : Weight) : Series := fun k => X (basis k)
def past (x : Series) : Series
  | 0 => 0
  | n+1 => x n

lemma taps (X : Weight) (i : ℕ) (k : Fin 3) (n r : ℕ) (hr : r < 3) :
    X (feed i k (basis (3*n+r))) =
      g i k r * mom X n + g i k (3+r) * past (mom X) n +
      g i k (6+r) * past (past (mom X)) n := by
  have h : feed i k (basis (3*n+r)) =
      g i k r • basis n + g i k (3+r) • (fun m => lag m n) +
      g i k (6+r) • (fun m => lag2 m n) := funext fun m => tap i k m n r hr
  have a : X (fun m => lag m n) = past (mom X) n := by
    cases n <;> simp [lag,past,mom] <;> first | rfl | exact map_zero X
  have b : X (fun m => lag2 m n) = past (past (mom X)) n := by
    match n with
    | 0 | 1 | _+2 => simp [lag2,past,mom]; first | rfl | exact map_zero X
  rw [h,map_add,map_add,map_smul,map_smul,map_smul,a,b]
  rfl

lemma prev_pack (x y z : Series) : prev (pack x y z) = pack (past x) (past y) (past z) := by
  funext i
  cases i <;> rfl

lemma node_step (p : Rule) (X Y Z : Weight) (n r : ℕ) (hr : r < 3) :
    mom (node p X Y Z) (3*n+r) =
       dot p r (pack (mom X) (mom Y) (mom Z) n) +
       dot p (3+r) (prev (pack (mom X) (mom Y) (mom Z)) n) +
       dot p (6+r) (prev (prev (pack (mom X) (mom Y) (mom Z))) n) := by
  change X (feed 0 p.1 (basis (3*n+r))) + Y (feed 1 p.2.1 (basis (3*n+r))) +
    Z (feed 2 p.2.2 (basis (3*n+r))) = _
  rw [taps _ _ _ _ _ hr,taps _ _ _ _ _ hr,taps _ _ _ _ _ hr]
  simp only [prev_pack,dot,pack]
  ring

lemma node_mom (p : Rule) (X Y Z : Weight) :
    mom (node p X Y Z) = unpack (block p (pack (mom X) (mom Y) (mom Z))) := by
  funext i
  generalize hn : i/3 = n
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with h|h|h
  all_goals
    simp only [unpack,hn,h,block,band,Prod.fst_add,Prod.snd_add]
    first
    | exact (show i = 3*n+0 by omega) ▸ node_step p X Y Z n 0 (by decide)
    | exact (show i = 3*n+1 by omega) ▸ node_step p X Y Z n 1 (by decide)
    | exact (show i = 3*n+2 by omega) ▸ node_step p X Y Z n 2 (by decide)

theorem moments (d : ℕ) (z : Bool) (x : Input) :
    mom (pulse d z x) = signal d z x := by
  induction d generalizing z x with
  | zero =>
    funext i
    simp [mom,pulse,node,single,feed,basis,C,signal,g,dot]
    ring
  | succ d ih => rw [pulse,node_mom,ih,ih,ih,signal]


def residue (d m : ℕ) : Fin (3^d) := ⟨m % 3^d, Nat.mod_lt _ (by positivity)⟩
def pick (d : ℕ) (i : Fin (3^d)) : Test := fun m => if residue d m = i then 1 else 0
def folded (d : ℕ) (X : Weight) : Fin (3^d) → F := fun i => X (pick d i)

theorem test_sum (d k : ℕ) (hk : k < 3^d) :
    basis k = ∑ i : Fin (3^d), C i.val k • pick d i := by
  funext m
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pick,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact (periodic d m k hk).symm

theorem fold_transform (d : ℕ) (X : Weight) (k : Fin (3^d)) :
    mom X k.val = ∑ i : Fin (3^d), folded d X i * (Nat.choose i.val k.val : F) := by
  rw [mom,test_sum d k.val k.isLt,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem fold_iff (d : ℕ) (X Y : Weight) :
    folded d X = folded d Y ↔ Agree (3^d) (mom X) (mom Y) := by
  constructor
  · intro e k hk
    exact (fold_transform d X ⟨k,hk⟩).trans (by rw [e,← fold_transform])
  · intro h
    apply OrbTriangle.injective
    funext k
    exact (fold_transform d X k).symm.trans ((h _ k.isLt).trans (fold_transform d Y k))

def register (d : ℕ) (z : Bool) (x : Input) : Fin (3^(d+1)) → F :=
  fun i => folded (d+1) (pulse d z x) i.rev

theorem bridge (d : ℕ) (z : Bool) (x y : Input) :
    register d z x = register d z y ↔ Shear.sees d z x y := by
  unfold Shear.sees
  rw [← moments,← moments,← fold_iff]
  constructor
  · intro h
    funext i
    simpa [register] using congrFun h i.rev
  · intro h
    unfold register
    rw [h]

theorem cyclic_kernel (d : ℕ) (z : Bool) (x y : Input) :
    register d z x = register d z y ↔
      ∀ s : Path, s.length = d → terminal (z && s.all (· == 0)) (x s - y s) :=
  (bridge d z x y).trans (kernel d z x y)

theorem both_frames (d : ℕ) (x y : Input)
    (h : register d true x = register d true y)
    (g : register d true (Shear.readdress d x) = register d true (Shear.readdress d y)) :
    ∀ s : Path, s.length = d → x s = y s :=
  Shear.two_frames d x y ((bridge _ _ _ _).mp h) ((bridge _ _ _ _).mp g)

#print axioms periodic
#print axioms moments
#print axioms bridge
#print axioms cyclic_kernel
#print axioms both_frames


abbrev RingVec (d : ℕ) := Fin (3^d) → F
def view (d : ℕ) (X : Weight) : RingVec d := fun i => folded d X i.rev
def inter (d : ℕ) (a : Fin 3) (x : RingVec d) : RingVec (d+1) := fun i =>
  if i.val%3 = a.val then x (residue d (i.val/3)) else 0
def mask (d : ℕ) (k : Fin 3) (x : RingVec d) : RingVec d := fun i =>
  x i - x (residue d (i.val + evenTap k)) + x (residue d (i.val + oddTap k))

lemma flip (d m : ℕ) (i : Fin (3^d)) :
    residue d m = i.rev ↔ m+i.val ≡ 3^d-1 [MOD 3^d] := by
  have h : i.rev.val + i.val = 3^d-1 := by simp [Fin.val_rev]; omega
  rw [Fin.ext_iff]
  change m%3^d = i.rev.val ↔ _
  conv_rhs => rw [← h]
  constructor
  · intro e
    exact (show m ≡ i.rev.val [MOD 3^d] from e.trans (Nat.mod_eq_of_lt i.rev.isLt).symm).add_right _
  · intro e
    exact Eq.trans (Nat.ModEq.add_right_cancel' _ e) (Nat.mod_eq_of_lt i.rev.isLt)

lemma slide (d m t : ℕ) (i : Fin (3^d)) :
    pick d i.rev (m+t) = pick d (residue d (i.val+t)).rev m := by
  have e : m + (residue d (i.val+t)).val ≡ (m+t)+i.val [MOD 3^d] := by
    change (m + (i.val+t)%3^d)%3^d = (m+t+i.val)%3^d
    rw [Nat.add_mod_mod,add_assoc,add_comm i.val]
  have he : (m+t)+i.val ≡ 3^d-1 [MOD 3^d] ↔
      m + (residue d (i.val+t)).val ≡ 3^d-1 [MOD 3^d] :=
    ⟨fun u => e.trans u, fun u => e.symm.trans u⟩
  simp only [pick,flip,he]

lemma insert_pick (d m : ℕ) (a : Fin 3) (i : Fin (3^(d+1))) :
    pick (d+1) i.rev (2-a.val+3*m) =
      if i.val%3 = a.val then pick d (residue d (i.val/3)).rev m else 0 := by
  have hi := i.isLt
  have hp := pow_succ (3:ℕ) d
  have hb := Nat.mod_lt m (by positivity : 0<3^d)
  have eq : (2-a.val+3*m)%(3^(d+1)) = 2-a.val+3*(m%3^d) := by
    have hc : 2-a.val+3*m = (2-a.val+3*(m%3^d))+(3*3^d)*(m/3^d) := by
      rw [mul_assoc,add_assoc,← mul_add,Nat.mod_add_div]
    rw [pow_succ',hc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp only [pick,Fin.ext_iff,Fin.val_rev,residue,eq,Nat.mod_eq_of_lt (by omega : i.val/3<3^d)]
  split_ifs <;> first | rfl | omega

lemma insert_view (d : ℕ) (a : Fin 3) (X : Weight) (i : Fin (3^(d+1))) :
    X (fun m => pick (d+1) i.rev (2-a.val+3*m)) = inter d a (view d X) i := by
  simp only [insert_pick,inter]
  split
  · rfl
  · exact map_zero X

lemma masked (d : ℕ) (a k : Fin 3) (X : Weight) :
    view (d+1) (X.comp (feed a.val k)) = mask (d+1) k (inter d a (view d X)) := by
  funext i
  have h : feed a.val k (pick (d+1) i.rev) =
      (fun m => pick (d+1) i.rev (2-a.val+3*m)) -
      (fun m => pick (d+1) (residue (d+1) (i.val+evenTap k)).rev (2-a.val+3*m)) +
      (fun m => pick (d+1) (residue (d+1) (i.val+oddTap k)).rev (2-a.val+3*m)) := by
    funext m
    simp only [feed,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply]
    rw [add_right_comm (2-a.val) (evenTap k),add_right_comm (2-a.val) (oddTap k),
        slide _ _ (evenTap k),slide _ _ (oddTap k)]
  change X (feed _ _ _) = _
  rw [h,map_add,map_sub,insert_view,insert_view,insert_view]
  rfl


def join (d : ℕ) (p : Rule) (x y z : RingVec d) : RingVec (d+1) :=
  mask (d+1) p.1 (inter d 0 x) + mask (d+1) p.2.1 (inter d 1 y) +
    mask (d+1) p.2.2 (inter d 2 z)

def display : (d : ℕ) → Bool → Input → RingVec (d+1)
  | 0,z,x => join 0 (rule z) (fun _ => (x []).1) (fun _ => (x []).2.1) (fun _ => (x []).2.2)
  | d+1,z,x => join (d+1) (rule z) (display d z (child x 0))
      (display d false (child x 1)) (display d false (child x 2))

lemma joined (d : ℕ) (p : Rule) (X Y Z : Weight) :
    view (d+1) (node p X Y Z) = join d p (view d X) (view d Y) (view d Z) := by
  rw [join,← masked,← masked,← masked]
  rfl

lemma lone (v : F) : view 0 (single v) = fun _ => v := by
  funext i
  have h : residue 0 0 = i.rev := Fin.ext (by have hi := i.rev.isLt; change i.rev.val < 1 at hi; change 0 = i.rev.val; omega)
  change v * pick 0 i.rev 0 = v
  rw [pick,ite_eq_left h,mul_one]

theorem actual (d : ℕ) (z : Bool) (x : Input) :
    display d z x = register d z x := by
  change display d z x = view (d+1) (pulse d z x)
  induction d generalizing x z with
  | zero => rw [pulse,joined,lone,lone,lone,display]
  | succ d ih => rw [pulse,joined,← ih,← ih,← ih,display]

theorem equal_iff (d : ℕ) (z : Bool) (x y : Input) :
    display d z x = display d z y ↔ Agree (3^(d+1)) (signal d z x) (signal d z y) := by
  rw [actual,actual]
  exact bridge d z x y

theorem recover (d : ℕ) (x y : Input)
    (h : display d true x = display d true y)
    (g : display d true (Shear.readdress d x) = display d true (Shear.readdress d y)) :
    ∀ s : Path, s.length = d → x s = y s :=
  Shear.two_frames d x y ((equal_iff _ _ _ _).mp h) ((equal_iff _ _ _ _).mp g)

#print axioms masked
#print axioms actual
#print axioms equal_iff
#print axioms recover

end OrbDelay.Cyclic





