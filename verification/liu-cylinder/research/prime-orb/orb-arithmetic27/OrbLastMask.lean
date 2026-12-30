import OrbReturns
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

import OrbCyclic






namespace OrbDigit
abbrev F := ZMod 3
abbrev Jet := F × F × F × F × F
def up : Jet →+ Jet where
  toFun x := (x.1, x.2.1+x.1, x.2.2.1+x.2.1, x.2.2.2.1+x.2.2.1,
    x.2.2.2.2+x.2.2.2.1)
  map_zero' := by simp
  map_add' := by intro x y; simp; grind

def times : ℕ → Jet → Jet
  | 0, v => v
  | n+1, v => up (times n v)

def wave (n : ℕ) := times n (1,0,0,0,0)
set_option maxRecDepth 4096 in
lemma wrap : ∀ z : ZMod 9, wave (z+1).val = up (wave z.val) := by decide +kernel

def digit (x : Jet) : F :=
  let (_,a,b,c,e) := x
  (-e + (a+b) * (a-b-a^2) + a * c)

lemma unchanged (a b c e : F) :
    digit (up (1,a,b,c,e)) = digit (1,a,b,c,e) := by
  have ha : a^3 = a := (by decide : ∀ y : F, y^3 = y) a
  simp [digit, up]
  grind

lemma times3 (n : ℕ) (a b c e : F) :
    times (3*n) (1,a,b,c,e) = (1,a,b,c+n,e+n*a) := by
  induction n with
  | zero => simp [times]
  | succ n ih =>
    rw [Nat.mul_succ, times, times, times, ih]
    simp [up]
    grind

variable {N : ℕ} [NeZero N]
abbrev Vec (N : ℕ) := ZMod N → F

def ex (h : 9 ∣ N) (i : ZMod N) := ZMod.castHom h (ZMod 9) (-i)
def profile (h : 9 ∣ N) (x : Vec N) : Jet := ∑ i, x i • wave (ex h i).val

def slide (n : ℕ) (x : Vec N) : Vec N := fun i => x (i+n)

lemma up_smul (r : F) (j : Jet) : up (r • j) = r • up j := by
  simp [up, mul_add]

lemma profile_step (h : 9 ∣ N) (x : Vec N) :
    profile h (slide 1 x) = up (profile h x) := by
  unfold profile
  rw [map_sum, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
    (fun i => up (x i • wave (ex h i).val))]
  apply Finset.sum_congr rfl
  intro i _
  have he : ex h i = ex h (i+1) + 1 := by
    unfold ex
    rw [map_neg, map_neg, map_add, map_one]
    grind
  rw [he, wrap, up_smul]
  simp [slide]

lemma profile_slide (h : 9 ∣ N) (n : ℕ) (x : Vec N) :
    profile h (slide n x) = times n (profile h x) := by
  induction n with
  | zero => rw [show slide 0 x = x by funext i; simp [slide], times]
  | succ n ih =>
    have he : slide (n+1) x = slide 1 (slide n x) := by
      funext i
      simp [slide, add_comm, add_left_comm]
    rw [he, profile_step, ih, times]

lemma profile_three (h : 9 ∣ N) (x y z : Vec N) :
    profile h (x-y+z) = profile h x - profile h y + profile h z := by
  simp only [profile, Pi.add_apply, Pi.sub_apply, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]



def low (x : Jet) := 1 - digit x - x.2.1
def bump (a b : ℕ) (v : Jet) := v - times a v + times b v
def mask (k : F) : Jet → Jet :=
  if k=0 then bump 4 5 else if k=1 then bump 2 5 else bump 2 1

lemma base_mask : ∀ k : F, (mask k (wave 0)).1 = 1 ∧
    digit (mask k (wave 0)) = k ∧ low (mask k (wave 0)) = 0 := by decide +kernel

lemma shifted (n : ℕ) (v : Jet) (hv : v.1 = 1) :
    (times n v).1 = 1 ∧ digit (times n v) = digit v ∧ low (times n v) = low v - n := by
  induction n with
  | zero => simp [times,hv]
  | succ n ih =>
    have hu : digit (up (times n v)) = digit (times n v) := by
      have ht := ih.1
      generalize times n v = w at ht ⊢
      obtain ⟨m,a,b,c,e⟩ := w
      change m = 1 at ht
      subst m
      exact unchanged a b c e
    rw [times]
    unfold low at *
    rw [hu]
    simp only [up, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_succ]
    grind

lemma upper (a b : ℕ) (v : Jet) (hv : v.1 = 1) :
    (bump (3*a) (3*b) v).1 = 1 ∧
    digit (bump (3*a) (3*b) v) = digit v ∧ low (bump (3*a) (3*b) v) = low v := by
  obtain ⟨m,l,r,s,t⟩ := v
  change m = 1 at hv
  subst m
  simp [bump,times3,low,digit]
  grind


def diff (a b : ℕ) (x : Vec N) := x - slide a x + slide b x
def offsets (k : F) : ℕ × ℕ :=
  if k=0 then (4,5) else if k=1 then (2,5) else (2,1)
def first (k : F) (x : Vec N) := diff (offsets k).1 (offsets k).2 x

def higher : List (ℕ × ℕ) → Vec N → Vec N
  | [], x => x
  | (a,b)::l, x => higher l (diff (3*a) (3*b) x)

lemma profile_diff (h : 9 ∣ N) (a b : ℕ) (x : Vec N) :
    profile h (diff a b x) = bump a b (profile h x) := by
  rw [diff, profile_three, profile_slide, profile_slide, bump]

lemma keep (h : 9 ∣ N) (l : List (ℕ × ℕ)) (x : Vec N) (hx : (profile h x).1 = 1) :
    digit (profile h (higher l x)) = digit (profile h x) ∧
    low (profile h (higher l x)) = low (profile h x) := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    have hu := upper a b (profile h x) hx
    have eq := profile_diff h (3*a) (3*b) x
    rw [← eq] at hu
    rw [higher]
    exact ⟨(ih _ hu.1).1.trans hu.2.1, (ih _ hu.1).2.trans hu.2.2⟩

def pulse (K : ZMod N) : Vec N := fun i => if i=K then 1 else 0

lemma pulse_zero (h : 9 ∣ N) : profile h (pulse 0) = wave 0 := by
  simp [profile, pulse, ite_smul, ex]

lemma pulse_shift (K : ZMod N) : pulse K = slide (-K).val (pulse 0) := by
  funext i
  simp [pulse, slide, ← sub_eq_add_neg, sub_eq_zero]

omit [NeZero N] in
lemma slide_comm (n a b : ℕ) (x : Vec N) :
    diff a b (slide n x) = slide n (diff a b x) := by
  funext i
  simp [diff, slide, add_assoc, add_comm, add_left_comm]

lemma shifted_mask (h : 9 ∣ N) (k : F) (K : ZMod N) :
    profile h (first k (pulse K)) = times (-K).val (mask k (wave 0)) := by
  rw [first, pulse_shift, slide_comm, profile_slide, profile_diff, pulse_zero]
  unfold offsets mask
  split_ifs <;> rfl

lemma negative (h : 9 ∣ N) (K : ZMod N) :
    (0 : F) - ((-K).val : F) = (K.val : F) := by
  have hd : 3 ∣ N := dvd_trans (by decide : 3 ∣ 9) h
  let f := ZMod.castHom hd F
  have val (x : ZMod N) : (x.val : F) = f x := by
    rw [← map_natCast f x.val, ZMod.natCast_zmod_val]
  rw [val, val, map_neg, zero_sub, neg_neg]

theorem decode (h : 9 ∣ N) (K : ZMod N) (k : F) (l : List (ℕ × ℕ)) :
    let j := profile h (higher l (first k (pulse K)))
    digit j = k ∧ low j = (K.val : F) := by
  have hb := base_mask k
  have hs := shifted (-K).val _ hb.1
  rw [← shifted_mask h k K] at hs
  have hu := keep h l _ hs.1
  dsimp only
  rw [hu.1, hu.2, hs.2.1, hs.2.2, hb.2.1, hb.2.2, negative h K]
  exact ⟨rfl,rfl⟩

/-- Equating coefficients in D Y = (1+t) Y' for a unit jet. -/
def logCoeffs (a b c e : F) : F × F × F × F :=
  let u := a
  let v := a + 2*b - a*u
  let w := 2*b + 3*c - b*u - a*v
  let r := 3*c + 4*e - c*u - b*v - a*w
  (u,v,w,r)

theorem log_digit (a b c e : F) :
    (logCoeffs a b c e).2.2.2 = -digit (1,a,b,c,e) := by
  have ha : a^3 = a := (by decide : ∀ y : F, y^3 = y) a
  simp only [logCoeffs, digit]
  grind

def word : ℕ → List F → List (ℕ × ℕ)
  | _, [] => []
  | q, k::l => (q*(offsets k).1, q*(offsets k).2)::word (3*q) l

theorem level (d : ℕ) (K : ZMod (3^(d+2))) (k : F) (tail : List F) :
    let h : 9 ∣ 3^(d+2) := pow_dvd_pow 3 (show 2 ≤ d+2 by omega)
    let j := profile h (higher (word 1 tail) (first k (pulse K)))
    digit j = k ∧ low j = (K.val : F) := by
  exact decode _ _ _ _

def lower (x : Jet) := (x.1,x.2.1,x.2.2.1,x.2.2.2.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem sharp :
    let h : 9 ∣ 9 := dvd_refl _
    let y := profile h (diff 12 15 (first 0 (pulse 0)))
    let z := profile h (diff 6 15 (first 2 (pulse 4)))
    lower y = lower z ∧ y.2.2.2.2 ≠ z.2.2.2.2 := by
  dsimp only
  rw [profile_diff, profile_diff, shifted_mask, shifted_mask]
  decide +kernel

theorem mass (h : 9 ∣ N) (l : List (ℕ × ℕ)) (x : Vec N) (hx : (profile h x).1 = 1) :
    (profile h (higher l x)).1 = 1 := by
  induction l generalizing x with
  | nil => exact hx
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    rw [higher]
    apply ih
    rw [profile_diff]
    exact (upper a b (profile h x) hx).1

def logRead (j : Jet) : F := (logCoeffs j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2).2.2.2

theorem read_cyclic (h : 9 ∣ N) (K : ZMod N) (k : F) (l : List (ℕ × ℕ)) :
    let j := profile h (higher l (first k (pulse K)))
    j.1 = 1 ∧ -logRead j = k ∧ 1 - k - j.2.1 = (K.val : F) := by
  have hm := mass h l (first k (pulse K)) (by
    rw [shifted_mask]
    exact (shifted (-K).val _ (base_mask k).1).1)
  have hd := decode h K k l
  dsimp only at hd ⊢
  generalize profile h (higher l (first k (pulse K))) = j at hd hm ⊢
  obtain ⟨m,a,b,c,e⟩ := j
  change m = 1 at hm
  subst m
  have hz := hd.2
  unfold low at hz
  rw [hd.1] at hz
  exact ⟨rfl, by rw [logRead, log_digit, neg_neg]; exact hd.1, hz⟩

/-- Multiply by the arbitrary higher unit 1 + u t³ modulo t⁵. -/
def suffix (u : F) (x : Jet) : Jet :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1+u*x.1,x.2.2.2.2+u*x.2.1)

theorem unit_suffix (k u : F) (n : ℕ) :
    let j := suffix u (times n (mask k (wave 0)))
    j.1 = 1 ∧ digit j = k ∧ low j = -(n : F) := by
  have hb := base_mask k
  have ht := shifted n _ hb.1
  rw [hb.2.1, hb.2.2, zero_sub] at ht
  dsimp only
  generalize times n (mask k (wave 0)) = y at ht ⊢
  obtain ⟨m,a,b,c,e⟩ := y
  simp only [suffix, low, digit] at ht ⊢
  grind

/- Standalone extension of Digit.lean. -/
omit [NeZero N] in
lemma cube (a b : ℕ) (x : Vec N) :
    diff a b (diff a b (diff a b x)) = diff (3*a) (3*b) x := by
  funext i
  have mul (n : ℕ) : 3*n = n+n+n := by omega
  simp only [diff, slide, Pi.add_apply, Pi.sub_apply, mul, Nat.cast_add,
    add_right_comm i (b : ZMod N) (a : ZMod N),
    add_right_comm (i+(a : ZMod N)) (b : ZMod N) (a : ZMod N),
    add_right_comm (i+(b : ZMod N)) (b : ZMod N) (a : ZMod N),
    ← add_assoc i (a : ZMod N) (a : ZMod N), ← add_assoc i (b : ZMod N) (b : ZMod N),
    ← add_assoc i ((a : ZMod N)+a) (a : ZMod N),
    ← add_assoc i ((b : ZMod N)+b) (b : ZMod N)]
  grind

omit [NeZero N] in
lemma scale (d a b : ℕ) (x y : Vec N) (he : diff a b x = diff a b y) :
    diff (3^d*a) (3^d*b) x = diff (3^d*a) (3^d*b) y := by
  induction d with
  | zero => simpa using he
  | succ d ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.mul_assoc, ← cube, ← cube, ih]

theorem cancel (d a b : ℕ) {x y : Vec (3^d)} (he : diff a b x = diff a b y) : x = y := by
  have hh := scale d a b x y he
  have eq (z : Vec (3^d)) : diff (3^d*a) (3^d*b) z = z := by
    funext i
    simp only [diff, slide, Pi.add_apply, Pi.sub_apply, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero, sub_self, zero_add]
  rwa [eq,eq] at hh

omit [NeZero N] in
lemma comm (a b c d : ℕ) (x : Vec N) :
    diff c d (diff a b x) = diff a b (diff c d x) := by
  rw [diff, ← slide_comm, ← slide_comm]
  unfold diff
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, slide]
  grind

omit [NeZero N] in
lemma across (l : List (ℕ × ℕ)) (a b : ℕ) (x : Vec N) :
    higher l (diff a b x) = diff a b (higher l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c,d⟩ := p
    rw [higher,higher,comm _ _ (3*c) (3*d),ih]

def restrict (d r : ℕ) (x : Vec (3^(d+1))) : Vec (3^d) :=
  fun i => x (↑(r+3*i.val : ℕ))

lemma restrict_slide (d r a : ℕ) (x : Vec (3^(d+1))) :
    restrict d r (slide (3*a) x) = slide a (restrict d r x) := by
  funext i
  simp only [restrict, slide]
  congr 1
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, pow_succ',
    Nat.add_assoc, ← Nat.mul_add]
  apply Nat.ModEq.add_left
  apply Nat.ModEq.mul_left'
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

lemma restrict_diff (d r a b : ℕ) (x : Vec (3^(d+1))) :
    restrict d r (diff (3*a) (3*b) x) = diff a b (restrict d r x) := by
  unfold diff
  rw [← restrict_slide, ← restrict_slide]
  rfl

lemma restrict_pulse (d K : ℕ) :
    restrict d (K%3) (pulse (K : ZMod (3^(d+1)))) = pulse ((K/3 : ℕ) : ZMod (3^d)) := by
  funext i
  simp only [restrict, pulse]
  have equiv : (↑(K%3 + 3*i.val : ℕ) : ZMod (3^(d+1))) = ↑K ↔
      i = ((K/3 : ℕ) : ZMod (3^d)) := by
    rw [ZMod.natCast_eq_natCast_iff, pow_succ']
    have h : i = ((K/3 : ℕ) : ZMod (3^d)) ↔ i.val ≡ K/3 [MOD 3^d] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [h]
    have eq : K ≡ K%3 + 3*(K/3) [MOD 3*3^d] := by rw [Nat.mod_add_div]
    constructor
    · intro hm
      exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (hm.trans eq))
    · intro hm
      exact ((hm.mul_left' 3).add_left _).trans eq.symm
  simp only [equiv]

lemma restrict_higher (d r q : ℕ) (l : List F) (x : Vec (3^(d+1))) :
    restrict d r (higher (word (3*q) l) x) = higher (word q l) (restrict d r x) := by
  induction l generalizing q x with
  | nil => rfl
  | cons k l ih =>
    rw [word, word, higher, higher, ih]
    simp only [Nat.mul_assoc, restrict_diff]

def chain (l : List F) (x : Vec N) :=
  match l with
  | [] => x
  | k::w => higher (word 1 w) (first k x)

lemma restrict_tail (d r : ℕ) (l : List F) (x : Vec (3^(d+1))) :
    restrict d r (higher (word 1 l) x) = chain l (restrict d r x) := by
  cases l with
  | nil => rfl
  | cons k l =>
    rw [word, higher, restrict_higher, restrict_diff]
    simp only [Nat.one_mul, chain, first]

def signal (d K : ℕ) (l : List F) := chain l (pulse (K : ZMod (3^d)))

lemma residue (d K : ℕ) :
    ((K : ZMod (3^(d+2))).val : F) = (K : F) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd K (pow_dvd_pow 3 (show 1 ≤ d+2 by omega))

theorem peel (d K R : ℕ) (k b : F) (l w : List F)
    (he : signal (d+2) K (k::l) = signal (d+2) R (b::w)) :
    k=b ∧ K%3=R%3 ∧ signal (d+1) (K/3) l = signal (d+1) (R/3) w := by
  have left := level d (K : ZMod (3^(d+2))) k l
  have right := level d (R : ZMod (3^(d+2))) b w
  simp only [signal,chain] at he
  dsimp only at left right
  rw [he, residue] at left
  rw [residue] at right
  have key := left.1.symm.trans right.1
  have hr : K%3 = R%3 :=
    (ZMod.natCast_eq_natCast_iff' K R 3).mp (left.2.symm.trans right.2)
  refine ⟨key,hr,?_⟩
  subst b
  unfold first at he
  rw [across,across] at he
  have eq := cancel _ _ _ he
  have e := congrArg (restrict (d+1) (K%3)) eq
  rw [restrict_tail,restrict_pulse,hr,restrict_tail,restrict_pulse] at e
  exact e


theorem earlier (d K R : ℕ) (l w : List F)
    (hl : l.length = d+1) (hw : w.length = d+1)
    (he : signal (d+1) K l = signal (d+1) R w) :
    l.take d = w.take d ∧ K % 3^d = R % 3^d ∧
    signal 1 (K / 3^d) (l.drop d) = signal 1 (R / 3^d) (w.drop d) := by
  induction d generalizing K R l w with
  | zero =>
    simp only [pow_zero, Nat.mod_one, Nat.div_one, List.take_zero, List.drop_zero]
    exact ⟨trivial,trivial,he⟩
  | succ d ih =>
    obtain _ | ⟨k,l⟩ := l
    · simp at hl
    obtain _ | ⟨b,w⟩ := w
    · simp at hw
    obtain ⟨key,hr,hs⟩ := peel d K R k b l w he
    obtain ⟨hp,hk,ht⟩ := ih _ _ _ _ (by simpa using hl) (by simpa using hw) hs
    refine ⟨by simp [key,hp],?_,?_⟩
    · rw [pow_succ', Nat.mod_mul, Nat.mod_mul (x := R), hr,hk]
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ' 3 d] at ht
      exact ht

theorem public_prefix (d : ℕ) (rank : List F → ℕ) (controller : List F → List F)
    (compatible : ∀ x : List F, x.length = d+1 →
      rank x % 3^d = rank (x.take d) % 3^d)
    (unique : ∀ x y : List F, x.length = d → y.length = d →
      rank x % 3^d = rank y % 3^d → x = y)
    (lengths : ∀ x, (controller x).length = x.length)
    (u v : List F) (hu : u.length = d+1) (hv : v.length = d+1)
    (he : signal (d+1) (rank u) (controller u) = signal (d+1) (rank v) (controller v)) :
    u.take d = v.take d := by
  have hp := (earlier d _ _ _ _ ((lengths u).trans hu) ((lengths v).trans hv) he).2.1
  rw [compatible u hu, compatible v hv] at hp
  exact unique _ _ (by simp [hu]) (by simp [hv]) hp

def triple (x : Vec 3) := (x 0,x 1,x 2)
def terminal (r k : F) := triple (first k (pulse r))
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem last_pair : ∀ r s k b : F, terminal r k = terminal s b ↔
    (r=s ∧ k=b) ∨ (k=0 ∧ b=2 ∧ s=r+1) ∨ (k=2 ∧ b=0 ∧ r=s+1) := by
  decide +kernel

def prefixList (u : ℕ → F) (d : ℕ) := List.ofFn (fun i : Fin d => u i.val)

theorem infinite (rank : List F → ℕ) (controller : List F → List F)
    (compatible : ∀ d, ∀ x : List F, x.length = d+1 →
      rank x % 3^d = rank (x.take d) % 3^d)
    (unique : ∀ d, ∀ x y : List F, x.length = d → y.length = d →
      rank x % 3^d = rank y % 3^d → x = y)
    (lengths : ∀ x, (controller x).length = x.length)
    (u v : ℕ → F)
    (he : ∀ d, signal (d+1) (rank (prefixList u (d+1))) (controller (prefixList u (d+1))) =
      signal (d+1) (rank (prefixList v (d+1))) (controller (prefixList v (d+1)))) :
    u = v := by
  funext i
  have hp := public_prefix (i+1) rank controller (compatible _) (unique _) lengths
    (prefixList u (i+2)) (prefixList v (i+2))
    (by simp [prefixList]) (by simp [prefixList]) (he (i+1))
  have val := congrArg (fun l : List F => l[i]?) hp
  simpa [prefixList, List.getElem?_take, -List.ofFn_succ] using val

omit [NeZero N] in
lemma higher_zero (l : List (ℕ × ℕ)) : higher l (0 : Vec N) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    rw [higher, show diff (3*a) (3*b) (0 : Vec N) = 0 by funext i; simp [diff,slide]]
    exact ih

omit [NeZero N] in
lemma chain_zero (l : List F) : chain l (0 : Vec N) = 0 := by
  cases l with
  | nil => rfl
  | cons k l =>
    rw [chain, show first k (0 : Vec N) = 0 by funext i; simp [first,diff,slide]]
    exact higher_zero _

lemma off (d K r : ℕ) (hr : r%3 ≠ K%3) :
    restrict d r (pulse (K : ZMod (3^(d+1)))) = 0 := by
  funext i
  have hn : (↑(r+3*i.val : ℕ) : ZMod (3^(d+1))) ≠ ↑K := by
    intro h
    rw [ZMod.natCast_eq_natCast_iff] at h
    have h3 := h.of_dvd (pow_dvd_pow 3 (show 1 ≤ d+1 by omega))
    change (r+3*i.val)%3 = K%3 at h3
    omega
  simp only [restrict, pulse, ite_eq_right hn, Pi.zero_apply]

lemma restrict_ext (d : ℕ) (x y : Vec (3^(d+1)))
    (he : ∀ r : ℕ, r<3 → restrict d r x = restrict d r y) : x=y := by
  funext i
  have hi := ZMod.val_lt i
  have hit : i.val < 3 * 3^d := lt_of_lt_of_eq hi (pow_succ' 3 d)
  have z := congrFun (he (i.val%3) (Nat.mod_lt _ (by decide))) ((i.val/3 : ℕ) : ZMod (3^d))
  simp only [restrict,ZMod.val_natCast_of_lt (show i.val/3 < 3^d by omega),
    Nat.mod_add_div, ZMod.natCast_zmod_val] at z
  exact z

lemma join (d K R : ℕ) (k : F) (l w : List F)
    (hr : K%3=R%3)
    (he : signal d (K/3) l = signal d (R/3) w) :
    signal (d+1) K (k::l) = signal (d+1) R (k::w) := by
  simp only [signal, chain, first, across]
  congr 1
  apply restrict_ext
  intro r h
  rw [restrict_tail, restrict_tail]
  by_cases e : r = K%3
  · rw [e,restrict_pulse,hr,restrict_pulse]
    exact he
  · rw [off _ K r (by omega),off _ R r (by omega),chain_zero,chain_zero]

def rule : ℕ → Bool → ℕ → List F
  | 0, _, _ => []
  | n+1, z, K =>
    (if z then -(K:F) else (K:F)) :: rule n (z && decide (K%3=0)) (K/3)

def out (d : ℕ) (z : Bool) (K : ℕ) := signal (d+1) K (rule (d+1) z K)

lemma step_iff (d : ℕ) (z : Bool) (K R : ℕ) :
    out (d+1) z K = out (d+1) z R ↔ K%3=R%3 ∧
      out d (z && decide (K%3=0)) (K/3) = out d (z && decide (K%3=0)) (R/3) := by
  unfold out
  conv_lhs => rw [rule]
  conv_lhs => rhs; rw [rule]
  constructor
  · intro he
    obtain ⟨_,hr,ht⟩ := peel _ _ _ _ _ _ _ he
    rw [← hr] at ht
    exact ⟨hr,ht⟩
  · rintro ⟨hr,ht⟩
    have eq := (ZMod.natCast_eq_natCast_iff' K R 3).mpr hr
    rw [← hr,← eq]
    exact join _ _ _ _ _ _ hr ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma small : ∀ (z : Bool) (k r : Fin 3), out 0 z k.val = out 0 z r.val ↔
    k.val=r.val ∨ (z=true ∧ ((k.val=0 ∧ r.val=1) ∨ (k.val=1 ∧ r.val=0))) := by
  decide +kernel

theorem only_pair (d : ℕ) (z : Bool) (K R : ℕ) (hk : K<3^(d+1)) (hr : R<3^(d+1)) :
    out d z K = out d z R ↔
    K=R ∨ (z=true ∧ ((K=0 ∧ R=3^d) ∨ (K=3^d ∧ R=0))) := by
  induction d generalizing z K R with
  | zero => exact small z ⟨K,hk⟩ ⟨R,hr⟩
  | succ d ih =>
    have ht := pow_succ' 3 (d+1)
    have hk' : K/3<3^(d+1) := by omega
    have hr' : R/3<3^(d+1) := by omega
    rw [step_iff, ih _ _ _ hk' hr', Bool.and_eq_true, decide_eq_true_eq]
    have hm := pow_succ' 3 d
    cases z <;> simp only [Bool.false_eq_true, false_and, or_false, true_and] <;> omega


def report (d : ℕ) (k : Fin (3^(d+1))) := out d true k.val

theorem number (d : ℕ) :
    (Finset.univ.image (report d)).card = 3^(d+1)-1 := by
  let A : Fin (3^(d+1)) := ⟨0,by positivity⟩
  have hp : 0<3^d := by positivity
  let B : Fin (3^(d+1)) := ⟨3^d,by rw [pow_succ']; omega⟩
  have diff : A ≠ B := by
    intro h
    have e : 0 = 3^d := congrArg Fin.val h
    omega
  have eq : report d A = report d B :=
    (only_pair d true A.val B.val A.isLt B.isLt).mpr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
  let S := (Finset.univ : Finset (Fin (3^(d+1)))).erase B
  have hi : Set.InjOn (report d) S := by
    intro x hx y hy he
    rcases (only_pair d true x.val y.val x.isLt y.isLt).mp he with e | ⟨_,e|e⟩
    · exact Fin.ext e
    · exact ((Finset.mem_erase.mp hy).1 (Fin.ext e.2)).elim
    · exact ((Finset.mem_erase.mp hx).1 (Fin.ext e.1)).elim
  have images : Finset.univ.image (report d) = S.image (report d) := by
    ext y
    constructor
    · intro he
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
      by_cases e : x = B
      · subst x
        exact Finset.mem_image.mpr ⟨A, Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩,eq⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩,rfl⟩
    · intro he
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  rw [images,Finset.card_image_of_injOn hi]
  unfold S
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

open Filter Topology
theorem report_limit :
    Tendsto (fun d : ℕ => ((Finset.univ.image (report d)).card : ℝ) / (3:ℝ)^(d+1))
      atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h' : Tendsto (fun n : ℕ => (1/3 : ℝ)^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using h.mul_const (1/3 : ℝ)
  have e (d : ℕ) : ((Finset.univ.image (report d)).card : ℝ) / (3:ℝ)^(d+1) =
      1 - (1/3:ℝ)^(d+1) := by
    rw [number, Nat.cast_sub (show (1:ℕ) ≤ 3^(d+1) from Nat.pow_pos (by decide)), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      sub_div, div_self (pow_ne_zero _ (by norm_num : (3:ℝ) ≠ 0)), div_pow, one_pow]
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h'

theorem lookahead (d : ℕ) (k r : Fin (3^(d+1))) (h : report d k = report d r) :
    k.val % 3^d = r.val % 3^d := by
  rcases (only_pair d true _ _ k.isLt r.isLt).mp h with e | ⟨_,e|e⟩
  · rw [e]
  · rw [e.1,e.2,Nat.zero_mod,Nat.mod_self]
  · rw [e.1,e.2,Nat.zero_mod,Nat.mod_self]

end OrbDigit
namespace OrbCounts
open ThreeLetters DelayedWords
variable {d x y : ℕ}

theorem observed (u v : Word (d+1)) (hx : inside x) (hy : inside y)
    (l w : List OrbDigit.F) (hl : l.length = d+1) (hw : w.length = d+1)
    (he : OrbDigit.signal (d+1) (eval (d+1) u x / 3) l =
      OrbDigit.signal (d+1) (eval (d+1) v y / 3) w) :
    agrees u v d := by
  apply (truncated u v hx hy (Nat.le_succ d)).mp
  apply (rank_iff (pass u hx) (pass v hy) d).mp
  exact Fin.ext (OrbDigit.earlier d _ _ _ _ hl hw he).2.1

noncomputable def refWord (d : ℕ) (i : ZMod (3^d)) : Word d :=
  Classical.choose ((complete d).2 (⟨i.val, ZMod.val_lt i⟩ : Fin (3^d)))

theorem hit (u : Word d) (hx : inside x) (i : ZMod (3^d)) :
    agrees u (refWord d i) d ↔ i = ((eval d u x / 3 : ℕ) : ZMod (3^d)) := by
  have hs : encode d (refWord d i) = ⟨i.val, ZMod.val_lt i⟩ :=
    Classical.choose_spec ((complete d).2 (⟨i.val, ZMod.val_lt i⟩ : Fin (3^d)))
  rw [← truncated u _ hx (show inside 1 from rfl) le_rfl,
    ← rank_iff (pass u hx) (pass _ (show inside 1 from rfl))]
  change rank d (eval d u x) = encode d (refWord d i) ↔ _
  rw [hs, Fin.ext_iff, ← ZMod.val_injective (n := 3^d) |>.eq_iff, ZMod.val_natCast]
  exact eq_comm

open CompleteLevels
variable (K L : Type*) [Field K] [Field L]
noncomputable def count277 (u : Word d) (x : ℕ) : OrbDigit.Vec (3^d) := fun i =>
  ↑(fixed K 277 d (eval d u x + delay d (refWord d i)) / 3^(d+1))

noncomputable def count139 (u : Word d) (x : ℕ) : OrbDigit.Vec (3^d) := fun i =>
  ↑(fixed L 139 (d+1) (eval d u x + delay d (refWord d i)) / 3^(d+2))

variable [IsAlgClosed K] [IsAlgClosed L] [CharP K 277] [CharP L 139]

theorem normalized (u : Word d) (hx : inside x) :
    count277 K u x = OrbDigit.pulse ((eval d u x / 3 : ℕ) : ZMod (3^d)) ∧
    count139 L u x = OrbDigit.pulse ((eval d u x / 3 : ℕ) : ZMod (3^d)) := by
  classical
  constructor
  · funext i
    have b := simultaneous K L u (refWord d i) hx (le_refl d)
    dsimp only at b
    rw [count277, b.1, OrbDigit.pulse]
    by_cases e : agrees u (refWord d i) d
    · rw [ite_eq_left e, ite_eq_left ((hit u hx i).mp e), Nat.div_self (by positivity), Nat.cast_one]
    · rw [ite_eq_right e, ite_eq_right (mt (hit u hx i).mpr e), Nat.zero_div, Nat.cast_zero]
  · funext i
    have b := simultaneous K L u (refWord d i) hx (le_refl d)
    dsimp only at b
    rw [count139, b.2, OrbDigit.pulse]
    by_cases e : agrees u (refWord d i) d
    · rw [ite_eq_left e, ite_eq_left ((hit u hx i).mp e), Nat.div_self (by positivity), Nat.cast_one]
    · rw [ite_eq_right e, ite_eq_right (mt (hit u hx i).mpr e), Nat.zero_div, Nat.cast_zero]

theorem arithmetic_prefix (u v : Word (d+1)) (hx : inside x) (hy : inside y)
    (l w : List OrbDigit.F) (hl : l.length = d+1) (hw : w.length = d+1)
    (he : OrbDigit.chain l (count277 K u x) = OrbDigit.chain w (count139 L v y)) :
    agrees u v d := by
  rw [(normalized K L u hx).1, (normalized K L v hy).2] at he
  exact observed u v hx hy l w hl hw he

def picture (d : ℕ) (u : Word (d+1)) := OrbDigit.report d (encode (d+1) u)

lemma true_address (u : Word d) (hx : inside x) :
    ((eval d u x / 3 : ℕ) : ZMod (3^d)) = ((encode d u).val : ZMod (3^d)) := by
  rw [← any_terminal u hx]
  rw [ZMod.natCast_eq_natCast_iff']
  exact (Nat.mod_mod _ _).symm

noncomputable def experiment (d : ℕ) (u : Word (d+1)) (x : ℕ) :=
  OrbDigit.chain (OrbDigit.rule (d+1) true (encode (d+1) u).val) (count277 K u x)

noncomputable def repeat139 (d : ℕ) (u : Word (d+1)) (x : ℕ) :=
  OrbDigit.chain (OrbDigit.rule (d+1) true (encode (d+1) u).val) (count139 L u x)

theorem measurement (u : Word (d+1)) (hx : inside x) :
    experiment K d u x = picture d u ∧ repeat139 L d u x = picture d u := by
  unfold experiment repeat139
  rw [(normalized K L u hx).1,(normalized K L u hx).2,true_address u hx]
  exact ⟨rfl,rfl⟩

theorem arithmetic_pair (u v : Word (d+1)) (hx : inside x) (hy : inside y) :
    experiment K d u x = repeat139 L d v y ↔ u = v ∨
      ((encode (d+1) u).val = 0 ∧ (encode (d+1) v).val = 3^d) ∨
      ((encode (d+1) u).val = 3^d ∧ (encode (d+1) v).val = 0) := by
  rw [(measurement K L u hx).1,(measurement K L v hy).2]
  unfold picture OrbDigit.report
  rw [OrbDigit.only_pair d _ _ _ (encode _ u).isLt (encode _ v).isLt]
  rw [← Fin.ext_iff, (complete (d+1)).1.eq_iff]
  simp

theorem all_images (d : ℕ) :
    (Finset.univ.image (picture d)).card = 3^(d+1) - 1 := by
  have eq : Finset.univ.image (picture d) = Finset.univ.image (OrbDigit.report d) := by
    ext y
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨encode _ u,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,rfl⟩ := (complete _).2 r
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  rw [eq,OrbDigit.number]

include L in
theorem actual_count (d : ℕ) (hx : inside x) :
    (Finset.univ.image (fun u => experiment K d u x)).card = 3^(d+1) - 1 := by
  have eq : (fun u => experiment K d u x) = picture d :=
    funext fun u => (measurement K L u hx).1
  rw [eq,all_images]

def zeros (d : ℕ) : Word (d+1) := fun _ => 0
def lastOne (d : ℕ) : Word (d+1) := fun i => if i.val = d then 1 else 0

lemma eval_zero (d : ℕ) : eval d (fun _ => 0) 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [eval, ih]; rfl

lemma eval_one (d : ℕ) :
    ∃ k : ℕ, eval (d+1) (lastOne d) 1 = 1 + 3^(d+1) * (1+3*k) := by
  induction d with
  | zero => exact ⟨15,by decide⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih
    have head : lastOne (d+1) 0 = 0 := by simp [lastOne]
    have tail : (fun i : Fin (d+1) => lastOne (d+1) i.succ) = lastOne d := by
      funext i
      simp [lastOne]
    rw [eval,head,tail,hk]
    refine ⟨k + 3^d * (1+3*k)^2 + (3^d)^2 * (1+3*k)^3,?_⟩
    change (1 + 3^(d+1) * (1+3*k))^3 = _
    simp only [pow_succ]
    ring

theorem zero_rank (d : ℕ) : (encode (d+1) (zeros d)).val = 0 := by
  unfold encode zeros rank
  rw [eval_zero]
  simp

theorem one_rank (d : ℕ) : (encode (d+1) (lastOne d)).val = 3^d := by
  obtain ⟨k,hk⟩ := eval_one d
  have he : eval (d+1) (lastOne d) 1 = 1+3*(3^d+3^(d+1)*k) := by
    rw [hk,pow_succ]
    ring
  change eval (d+1) (lastOne d) 1 / 3 % 3^(d+1) = 3^d
  rw [he,Nat.add_mul_div_left _ _ (by decide : 0<3)]
  have hp : 0 < 3^d := by positivity
  rw [show 1/3=0 by decide,Nat.zero_add,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by rw [pow_succ]; omega)

theorem zero_name (u : Word (d+1)) :
    (encode (d+1) u).val = 0 ↔ u = zeros d := by
  rw [← zero_rank d, ← Fin.ext_iff, (complete _).1.eq_iff]

theorem one_name (u : Word (d+1)) :
    (encode (d+1) u).val = 3^d ↔ u = lastOne d := by
  rw [← one_rank d, ← Fin.ext_iff, (complete _).1.eq_iff]

def address (d : ℕ) (v : OrbDigit.Vec (3^d)) : ℕ :=
  ∑ i, if v i = 1 then i.val else 0

lemma address_pulse (i : ZMod (3^d)) :
    address d (OrbDigit.pulse i) = i.val := by
  simp [address,OrbDigit.pulse]

def machine (d : ℕ) (v : OrbDigit.Vec (3^d)) :=
  OrbDigit.chain (OrbDigit.rule d true (address d v)) v

theorem read_counts (u : Word d) (hx : inside x) :
    address d (count277 K u x) = (encode d u).val ∧
    address d (count139 L u x) = (encode d u).val := by
  rw [(normalized K L u hx).1,(normalized K L u hx).2,true_address u hx,
    address_pulse,ZMod.val_natCast_of_lt (encode d u).isLt]
  exact ⟨rfl,rfl⟩

theorem tied_words (u v : Word (d+1)) (hx : inside x) (hy : inside y) :
    machine (d+1) (count277 K u x) = machine (d+1) (count139 L v y) ↔
    u = v ∨ (u = zeros d ∧ v = lastOne d) ∨ (u = lastOne d ∧ v = zeros d) := by
  unfold machine
  rw [(read_counts K L u hx).1,(read_counts K L v hy).2]
  change experiment K d u x = repeat139 L d v y ↔ _
  rw [arithmetic_pair K L u v hx hy, zero_name, one_name, one_name, zero_name]

theorem equal_inputs (u : Word d) (hx : inside x) :
    count277 K u x = count139 L u x :=
  (normalized K L u hx).1.trans (normalized K L u hx).2.symm

include L in
theorem tied277 (u v : Word (d+1)) (hx : inside x) (hy : inside y) :
    machine (d+1) (count277 K u x) = machine (d+1) (count277 K v y) ↔
    u = v ∨ (u = zeros d ∧ v = lastOne d) ∨ (u = lastOne d ∧ v = zeros d) := by
  rw [equal_inputs K L v hy]
  exact tied_words K L u v hx hy

include K in
theorem tied139 (u v : Word (d+1)) (hx : inside x) (hy : inside y) :
    machine (d+1) (count139 L u x) = machine (d+1) (count139 L v y) ↔
    u = v ∨ (u = zeros d ∧ v = lastOne d) ∨ (u = lastOne d ∧ v = zeros d) := by
  rw [← equal_inputs K L u hx]
  exact tied_words K L u v hx hy

include L in
theorem machine_count (d : ℕ) (hx : inside x) :
    (Finset.univ.image (fun u : Word (d+1) => machine (d+1) (count277 K u x))).card =
      3^(d+1) - 1 := by
  have eq : (fun u : Word (d+1) => machine (d+1) (count277 K u x)) =
      fun u => experiment K d u x := by
    funext u
    unfold machine
    rw [(read_counts K L u hx).1]
    rfl
  rw [eq,actual_count K L d hx]

theorem earlier_names (u v : Word (d+1)) (hx : inside x) (hy : inside y)
    (he : machine (d+1) (count277 K u x) = machine (d+1) (count139 L v y)) :
    agrees u v d := by
  rcases (tied_words K L u v hx hy).mp he with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst v
    intro i _
    rfl
  · intro i hi
    simp [zeros,lastOne,ne_of_lt hi]
  · intro i hi
    simp [zeros,lastOne,ne_of_lt hi]

def initial (u : ℕ → Digit) (d : ℕ) : Word d := fun i => u i.val

theorem infinite_names (u v : ℕ → Digit) (a b : ℕ → ℕ)
    (ha : ∀ d, inside (a d)) (hb : ∀ d, inside (b d))
    (he : ∀ d, machine (d+1) (count277 K (initial u (d+1)) (a d)) =
       machine (d+1) (count139 L (initial v (d+1)) (b d))) : u = v := by
  funext i
  have h := earlier_names K L (initial u (i+2)) (initial v (i+2))
    (ha (i+1)) (hb (i+1)) (he (i+1))
  exact h ⟨i, by omega⟩ (by simp)

#print axioms tied277
#print axioms tied139
#print axioms machine_count
#print axioms earlier_names
#print axioms infinite_names
#print axioms zero_rank
#print axioms one_rank
#print axioms read_counts
#print axioms tied_words
end OrbCounts



namespace OrbDelay.Cyclic
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def sample (n : ℕ) (x : OrbDigit.Vec (3^n)) : RingVec n := fun i => x i.val
def col (n : ℕ) (z : Bool) (K : ℕ) :=
  sample n (OrbDigit.signal n K (OrbDigit.rule n z K))

lemma sample_slide (n : ℕ) (x : OrbDigit.Vec (3^n)) (a : ℕ) (i : Fin (3^n)) :
    sample n x (residue n (i.val+a)) = OrbDigit.slide a x i.val := by
  unfold sample residue OrbDigit.slide
  simp only
  rw [← Nat.cast_add]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod]

lemma sample_mask (n : ℕ) (x : OrbDigit.Vec (3^n)) (k : Fin 3) :
    sample n (OrbDigit.first (k.val : F) x) = mask n k (sample n x) := by
  have e := (by decide +kernel : ∀ a : Fin 3,
      OrbDigit.offsets (a.val : F) = (evenTap a,oddTap a)) k
  funext i
  rw [mask,sample_slide,sample_slide,OrbDigit.first,e]
  rfl

lemma lift_lane (n K : ℕ) (a : Fin 3) (l : List F) :
    sample (n+1) (OrbDigit.higher (OrbDigit.word 1 l)
      (OrbDigit.pulse (↑(3*K+a.val : ℕ)))) =
    inter n a (sample n (OrbDigit.signal n K l)) := by
  funext i
  have hi := i.isLt
  have hp := pow_succ (3:ℕ) n
  have hlt : i.val/3 < 3^n := by omega
  have e (v : OrbDigit.Vec (3^(n+1))) :
      sample (n+1) v i = sample n (OrbDigit.restrict n (i.val%3) v) (residue n (i.val/3)) := by
    unfold sample OrbDigit.restrict residue
    simp only [Nat.mod_eq_of_lt hlt,ZMod.val_natCast_of_lt hlt,Nat.mod_add_div]
  rw [e,OrbDigit.restrict_tail,inter]
  split
  next h =>
    have u := OrbDigit.restrict_pulse n (3*K+a.val)
    rw [show (3*K+a.val)%3=a.val by omega,show (3*K+a.val)/3=K by omega] at u
    rw [h,u]
    rfl
  next h =>
    rw [OrbDigit.off _ _ _ (by omega),OrbDigit.chain_zero]
    rfl

def select (p : Rule) (a : Fin 3) := if a = 0 then p.1 else if a = 1 then p.2.1 else p.2.2

lemma col_step (n K : ℕ) (a : Fin 3) (z : Bool) :
    col (n+1) z (3*K+a.val) =
      mask (n+1) (select (rule z) a)
        (inter n a (col n (z && decide (a=0)) K)) := by
  have e := (by decide +kernel : ∀ (b : Bool) (i : Fin 3),
    (if b then -(i.val : F) else (i.val : F)) = ↑(select (rule b) i).val) z a
  have ha : (↑(3*K+a.val : ℕ) : F) = ↑a.val := by
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  have hb : decide ((3*K+a.val)%3 = 0) = decide (a=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  unfold col OrbDigit.signal
  rw [OrbDigit.rule,ha,e,hb,show (3*K+a.val)/3=K by omega,OrbDigit.chain,OrbDigit.first,
    OrbDigit.across,← OrbDigit.first,sample_mask,lift_lane]
  rfl



def indexed (d : ℕ) (w : ℕ → F) : Input := fun s =>
  (w (Shear.low s), w (Shear.low s + 3^d), w (Shear.low s + 2*3^d))

def part (w : ℕ → F) (a : Fin 3) := fun m => w (3*m+a.val)

lemma indexed_child (d : ℕ) (w : ℕ → F) (a : Fin 3) :
    child (indexed (d+1) w) a = indexed d (part w a) := by
  funext s
  simp only [indexed,child,Shear.low,part,pow_succ]
  congr 2 <;> first | omega | (congr 1; omega)

def place (n : ℕ) (k a : Fin 3) : RingVec n →ₗ[F] RingVec (n+1) where
  toFun x := mask (n+1) k (inter n a x)
  map_add' x y := by
    funext i
    simp only [mask,inter,Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext i
    simp only [mask,inter,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

lemma triples_sum (n : ℕ) {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    (∑ i ∈ Finset.range (3*n), f i) =
      (∑ i ∈ Finset.range n, f (3*i+0)) + (∑ i ∈ Finset.range n, f (3*i+1)) +
        (∑ i ∈ Finset.range n, f (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [Finset.sum_range_succ,ih,Nat.add_zero]
    ac_rfl

def mix (n : ℕ) (z : Bool) (w : ℕ → F) :=
  ∑ K ∈ Finset.range (3^n), w K • col n z K

theorem mix_step (n : ℕ) (z : Bool) (w : ℕ → F) :
    mix (n+1) z w = join n (rule z) (mix n z (part w 0))
      (mix n false (part w 1)) (mix n false (part w 2)) := by
  have h (a : Fin 3) :
      (∑ i ∈ Finset.range (3^n), w (3*i+a.val) • col (n+1) z (3*i+a.val)) =
      place n (select (rule z) a) a (mix n (z && decide (a=0)) (part w a)) := by
    rw [mix,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,col_step]
    rfl

  rw [mix,show Finset.range (3^(n+1)) = Finset.range (3*3^n) by rw [pow_succ'],triples_sum]
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [show (0 : Fin 3).val = 0 by rfl,show (1 : Fin 3).val = 1 by rfl,
    show (2 : Fin 3).val = 2 by rfl] at a b c
  rw [a,b,c]
  cases z <;> rfl

lemma mix_zero (w : ℕ → F) (z : Bool) : mix 0 z w = fun _ => w 0 := by
  funext i
  have e : (↑i.val : ZMod (3^0)) = ↑(0:ℕ) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simp [Nat.mod_one]
  simp [mix,col,OrbDigit.rule,OrbDigit.signal,OrbDigit.chain,sample,OrbDigit.pulse]

theorem expansion (d : ℕ) (w : ℕ → F) (z : Bool) :
    mix (d+1) z w = display d z (indexed d w) := by
  induction d generalizing w z with
  | zero =>
    rw [mix_step,mix_zero,mix_zero,mix_zero,display]
    rfl
  | succ d ih =>
    rw [mix_step,ih,ih,ih,display,indexed_child,indexed_child,indexed_child]

#print axioms col_step
#print axioms expansion



def weights (d : ℕ) (x : Input) (r : ℕ) : F :=
  let v := x (Shear.digits d (r%3^d))
  if r/3^d = 0 then v.1 else if r/3^d = 1 then v.2.1 else v.2.2

theorem index_back (d : ℕ) (x : Input) (s : Path) (hs : s.length = d) :
    indexed d (weights d x) s = x s := by
  subst d
  have e := Shear.low_bound s
  have p : 0 < 3^s.length := by positivity
  simp only [indexed,weights,Nat.add_mod_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt e,Shear.digits_low,Nat.div_eq_of_lt e,
    Nat.add_div_right _ p,Nat.add_mul_div_right _ _ p]
  simp

theorem weighted (d : ℕ) (z : Bool) (x : Input) :
    mix (d+1) z (weights d x) = display d z x := by
  rw [expansion,equal_iff]
  apply (kernel d z _ _).mpr
  intro s hs
  rw [index_back d x s hs,sub_self]
  unfold terminal
  split <;> simp

open ThreeLetters OrbCounts

def observe (d : ℕ) (z : Bool) (x : Input)
    (counts : ℕ → OrbDigit.Vec (3^(d+1))) : RingVec (d+1) :=
  ∑ r ∈ Finset.range (3^(d+1)), weights d x r • sample (d+1)
    (OrbDigit.chain (OrbDigit.rule (d+1) z (address (d+1) (counts r))) (counts r))

theorem observations (d : ℕ) (z : Bool) (x : Input)
    (counts : ℕ → OrbDigit.Vec (3^(d+1)))
    (h : ∀ r < 3^(d+1), counts r = OrbDigit.pulse (↑r)) :
    observe d z x counts = display d z x := by
  rw [← weighted,observe,mix]
  apply Finset.sum_congr rfl
  intro r hr
  have hl := Finset.mem_range.mp hr
  rw [h _ hl,address_pulse,ZMod.val_natCast_of_lt hl]
  rfl

variable (K L : Type*) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [CharP K 277] [CharP L 139]

noncomputable def family277 (d : ℕ) (a : ℕ → ℕ) (r : ℕ) :=
  count277 K (refWord (d+1) (↑r)) (a r)
noncomputable def family139 (d : ℕ) (a : ℕ → ℕ) (r : ℕ) :=
  count139 L (refWord (d+1) (↑r)) (a r)

theorem arithmetic (d : ℕ) (z : Bool) (x : Input) (a b : ℕ → ℕ)
    (ha : ∀ r < 3^(d+1), inside (a r)) (hb : ∀ r < 3^(d+1), inside (b r)) :
    observe d z x (family277 K d a) = display d z x ∧
    observe d z x (family139 L d b) = display d z x := by
  have e (r : ℕ) (u : ℕ) (hu : inside u) :
      (↑(ThreeLetters.eval (d+1) (refWord (d+1) (↑r)) u / 3 : ℕ) : ZMod (3^(d+1))) = ↑r :=
    ((hit (refWord (d+1) (↑r)) hu (↑r)).mp (fun _ _ => rfl)).symm
  constructor <;> apply observations <;> intro r hr
  · rw [family277,(normalized K L _ (ha r hr)).1,e _ _ (ha r hr)]
  · rw [family139,(normalized K L _ (hb r hr)).2,e _ _ (hb r hr)]

#print axioms weighted
#print axioms arithmetic



def invertFirst (x : Input) : Input := fun s => (-(x s).1,(x s).2)

theorem signed_match (d : ℕ) (z : Bool) (x y : Input)
    (h : display d z x = display d z y)
    (g : display d z (invertFirst x) = display d z (invertFirst y)) :
    ∀ s : Path, s.length = d → x s = y s := by
  intro s hs
  have a := (kernel d z x y).mp ((equal_iff _ _ _ _).mp h) s hs
  have b := (kernel d z _ _).mp ((equal_iff _ _ _ _).mp g) s hs
  have e : invertFirst x s - invertFirst y s = (-(x s-y s).1,(x s-y s).2) := by
    simp [invertFirst,sub_eq_add_neg,add_comm]
  rw [e] at b
  apply sub_eq_zero.mp
  exact (by decide +kernel : ∀ (u : Bool) (v : V), terminal u v →
    terminal u (-v.1,v.2) → v = 0) _ _ a b

theorem signed_counts (d : ℕ) (z : Bool) (x y : Input) (a b : ℕ → ℕ)
    (ha : ∀ r < 3^(d+1), inside (a r)) (hb : ∀ r < 3^(d+1), inside (b r))
    (h : observe d z x (family277 K d a) = observe d z y (family277 K d a))
    (g : observe d z (invertFirst x) (family139 L d b) =
         observe d z (invertFirst y) (family139 L d b)) :
    ∀ s : Path, s.length = d → x s = y s := by
  rw [(arithmetic K L d z x a b ha hb).1,(arithmetic K L d z y a b ha hb).1] at h
  rw [(arithmetic K L d z (invertFirst x) a b ha hb).2,(arithmetic K L d z (invertFirst y) a b ha hb).2] at g
  exact signed_match d z x y h g

theorem successor_counts (d : ℕ) (x y : Input) (a b : ℕ → ℕ)
    (ha : ∀ r < 3^(d+1), inside (a r)) (hb : ∀ r < 3^(d+1), inside (b r))
    (h : observe d true x (family277 K d a) = observe d true y (family277 K d a))
    (g : observe d true (Shear.readdress d x) (family139 L d b) =
         observe d true (Shear.readdress d y) (family139 L d b)) :
    ∀ s : Path, s.length = d → x s = y s := by
  rw [(arithmetic K L d true x a b ha hb).1,(arithmetic K L d true y a b ha hb).1] at h
  rw [(arithmetic K L d true (Shear.readdress d x) a b ha hb).2,
    (arithmetic K L d true (Shear.readdress d y) a b ha hb).2] at g
  exact recover d x y h g

#print axioms signed_match
#print axioms signed_counts
#print axioms successor_counts

end OrbDelay.Cyclic


namespace OrbDelay.Cyclic
open ThreeLetters OrbCounts

theorem last_zero (d : ℕ) (z : Bool) (K : ℕ) (hk : K < 3^(d+1)) :
    (OrbDigit.rule (d+1) z K).getLast? = some 0 ↔ K < 3^d := by
  induction d generalizing z K with
  | zero =>
    change K < 3 at hk
    exact (by decide +kernel : ∀ (b : Bool) (i : Fin 3),
        (OrbDigit.rule 1 b i.val).getLast? = some 0 ↔ i.val < 1) z ⟨K,hk⟩
  | succ d ih =>
    have h (a : F) (b : Bool) (k : ℕ) :
        (a :: OrbDigit.rule (d+1) b k).getLast? = (OrbDigit.rule (d+1) b k).getLast? := by
      rw [OrbDigit.rule]
      rfl
    rw [pow_succ] at hk
    rw [OrbDigit.rule,h,ih _ _ (by omega),pow_succ]
    omega

def measured (d : ℕ) (z : Bool) (v : OrbDigit.Vec (3^(d+1))) :=
  OrbDigit.rule (d+1) z (address (d+1) v)

def action (d : ℕ) (z : Bool) (v : OrbDigit.Vec (3^(d+1))) (w : F) : RingVec (d+1) :=
  let masks := measured d z v
  let level := if masks.getLast? = some 0 then -w else w
  level • sample (d+1) (OrbDigit.chain masks v)

def auto (d : ℕ) (z : Bool) (x : Input)
    (counts : ℕ → OrbDigit.Vec (3^(d+1))) : RingVec (d+1) :=
  ∑ r ∈ Finset.range (3^(d+1)), action d z (counts r) (weights d x r)

def signAt (d r : ℕ) (w : F) := if r < 3^d then -w else w

theorem act_pulse (d : ℕ) (z : Bool) (w : F) (r : ℕ) (hr : r < 3^(d+1)) :
    action d z (OrbDigit.pulse (↑r)) w = signAt d r w • col (d+1) z r := by
  simp only [action,measured,address_pulse,ZMod.val_natCast_of_lt hr,
    last_zero d z r hr,signAt,col,OrbDigit.signal]

theorem sign_weights (d : ℕ) (x : Input) (r : ℕ) :
    signAt d r (weights d x r) = weights d (invertFirst x) r := by
  simp only [signAt,weights,invertFirst,Nat.div_eq_zero_iff_lt (by positivity : 0 < 3^d)]
  split <;> rfl

variable (K L : Type*) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [CharP K 277] [CharP L 139]

include K in
theorem auto139 (d : ℕ) (z : Bool) (x : Input) (b : ℕ → ℕ)
    (hb : ∀ r < 3^(d+1), inside (b r)) :
    auto d z x (family139 L d b) = display d z (invertFirst x) := by
  rw [auto,← weighted,mix]
  apply Finset.sum_congr rfl
  intro r hr
  have hl := Finset.mem_range.mp hr
  have hu := hb r hl
  let u := refWord (d+1) (↑r)
  have e : (↑(ThreeLetters.eval (d+1) u (b r) / 3 : ℕ) : ZMod (3^(d+1))) = ↑r :=
    ((hit u hu (↑r)).mp (fun _ _ => rfl)).symm
  rw [family139,(normalized K L u hu).2,e,act_pulse _ _ _ _ hl,sign_weights]

theorem auto_counts (d : ℕ) (z : Bool) (x y : Input) (a b : ℕ → ℕ)
    (ha : ∀ r < 3^(d+1), inside (a r)) (hb : ∀ r < 3^(d+1), inside (b r))
    (h : observe d z x (family277 K d a) = observe d z y (family277 K d a))
    (g : auto d z x (family139 L d b) = auto d z y (family139 L d b)) :
    ∀ s : Path, s.length = d → x s = y s := by
  rw [(arithmetic K L d z x a b ha hb).1,(arithmetic K L d z y a b ha hb).1] at h
  rw [auto139 K L _ _ _ b hb,auto139 K L _ _ y b hb] at g
  exact signed_match d z x y h g

#print axioms last_zero
#print axioms act_pulse
#print axioms auto_counts

end OrbDelay.Cyclic

