import Lean

/-! Mixed digit cuts. Independent integer averaging for block-factorized
four-site contractions. No tensor, price, Mathlib or OpenAI imports.
The actual matrix factorization and separation interface are explained
in README.md; this file certifies the simultaneous port budget. -/
namespace CylinderMixed

structure Block where
  h : Nat
  u : Nat
  v : Nat

def bad (h t : Nat) : Nat := if t < h then 1 else 0
def defects (b : Block) : Nat := bad b.h b.u + bad b.h b.v

def port (b : Block) (side : Bool) : Nat :=
  min (4^b.h) (4^(if side then b.u else b.v))

def localMass (b : Block) : Nat := port b false + port b true

def height : List Block → Nat
  | [] => 0
  | b :: bs => b.h + height bs

def width : List Block → Nat
  | [] => 0
  | b :: bs => b.u + b.v + width bs

def missing : List Block → Nat
  | [] => 0
  | b :: bs => defects b + missing bs

def mass : List Block → Nat
  | [] => 1
  | b :: bs => localMass b * mass bs

theorem powPos (a n : Nat) (ha : 0 < a) : 0 < a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

theorem pow4_mono {x y : Nat} (h : x ≤ y) : (4:Nat)^x ≤ 4^y := by
  have e : y = x + (y-x) := by omega
  have hpos : 1 ≤ (4:Nat)^(y-x) := by
    have := powPos 4 (y-x) (by decide)
    omega
  calc
    4^x = 4^x * 1 := by simp
    _ ≤ 4^x * 4^(y-x) := Nat.mul_le_mul_left _ hpos
    _ = 4^y := by rw [← Nat.pow_add, ← e]

theorem port_cap (h t : Nat) : min (4^h) (4^t) ≤ (4:Nat)^h :=
  Nat.min_le_left _ _

theorem port_small (h t : Nat) (ht : t < h) :
    4 * min (4^h) (4^t) ≤ (4:Nat)^h := by
  calc
    _ ≤ 4 * 4^t := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    _ = 4^(t+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 4^h := pow4_mono (by omega)

/-- Every deficient direction contributes at most 5/8 on averaging.
Two deficient directions are even cheaper. -/
theorem local_bound (b : Block) :
    8^(defects b) * localMass b ≤ 5^(defects b) * (2*4^b.h) := by
  have bu := port_cap b.h b.u
  have bv := port_cap b.h b.v
  by_cases hu : b.u < b.h
  · have su := port_small b.h b.u hu
    by_cases hv : b.v < b.h
    · have sv := port_small b.h b.v hv
      simp only [defects, bad, if_pos hu, if_pos hv, localMass, port, Bool.false_eq_true, if_false, if_true]
      change 64 * (min (4^b.h) (4^b.v) + min (4^b.h) (4^b.u)) ≤ 25*(2*4^b.h)
      omega
    · simp only [defects, bad, if_pos hu, if_neg hv, localMass, port, Bool.false_eq_true, if_false, if_true]
      change 8 * (min (4^b.h) (4^b.v) + min (4^b.h) (4^b.u)) ≤ 5*(2*4^b.h)
      omega
  · by_cases hv : b.v < b.h
    · have sv := port_small b.h b.v hv
      simp only [defects, bad, if_neg hu, if_pos hv, localMass, port, Bool.false_eq_true, if_false, if_true]
      change 8 * (min (4^b.h) (4^b.v) + min (4^b.h) (4^b.u)) ≤ 5*(2*4^b.h)
      omega
    · simp only [defects, bad, if_neg hu, if_neg hv, localMass, port, Bool.false_eq_true, if_false, if_true]
      change min (4^b.h) (4^b.v) + min (4^b.h) (4^b.u) ≤ 2*4^b.h
      omega

theorem local_width (b : Block) (B : Nat) (hb : b.h ≤ B) :
    2*b.h ≤ b.u+b.v+B*defects b := by
  by_cases hu : b.u < b.h <;> by_cases hv : b.v < b.h <;>
    simp only [defects, bad, if_pos, if_neg, hu, hv] <;> omega

theorem width_bound (bs : List Block) (B : Nat)
    (hb : ∀ b ∈ bs, b.h ≤ B) :
    2*height bs ≤ width bs+B*missing bs := by
  induction bs with
  | nil => simp [height, width, missing]
  | cons b bs ih =>
    have h1 := local_width b B (hb b (by simp))
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    simp only [height, width, missing, Nat.mul_add]
    omega

theorem mass_bound (bs : List Block) :
    8^(missing bs)*mass bs ≤ 5^(missing bs)*(2^bs.length*4^(height bs)) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    calc
      _ = (8^(defects b)*localMass b)*(8^(missing bs)*mass bs) := by
        simp only [missing, mass, Nat.pow_add]
        ac_rfl
      _ ≤ (5^(defects b)*(2*4^b.h)) *
          (5^(missing bs)*(2^bs.length*4^(height bs))) :=
        Nat.mul_le_mul (local_bound b) ih
      _ = _ := by
        simp only [missing, List.length_cons, height, Nat.pow_add, Nat.pow_succ]
        ac_rfl

theorem strip (l d s t : Nat) (h : 8^(l+d)*s ≤ 5^(l+d)*t) :
    8^l*s ≤ 5^l*t := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    have hh : 8*(8^(l+d)*s) ≤ 5*(5^(l+d)*t) := by
      calc
        _ = 8^(l+d.succ)*s := by rw [Nat.add_succ,Nat.pow_succ]; ac_rfl
        _ ≤ _ := h
        _ = _ := by rw [Nat.add_succ,Nat.pow_succ]; ac_rfl
    omega

/-- The width budget is global; an individual block may be overallocated. -/
theorem single_bound (bs : List Block) (B l : Nat)
    (hB : 0 < B) (hcut : B*l ≤ height bs)
    (hw : width bs ≤ height bs) (hb : ∀ b ∈ bs, b.h ≤ B) :
    8^l*mass bs ≤ 5^l*(2^bs.length*4^(height bs)) := by
  have hh := width_bound bs B hb
  have hcount : height bs ≤ B*missing bs := by omega
  have hk : l ≤ missing bs := by
    by_cases good : l ≤ missing bs
    · exact good
    · have lt := Nat.mul_lt_mul_of_pos_left (show missing bs < l by omega) hB
      omega
  have e : missing bs = l+(missing bs-l) := by omega
  have hm := mass_bound bs
  rw [e] at hm
  exact strip l (missing bs-l) _ _ hm

def cutLoad : List Block → List Bool → Nat
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: bs, c :: cs => port b c * cutLoad bs cs

/-- Sum over all independent orientations, without constructing an
exponentially large explicit list of cuts. -/
def cutSum : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => cutSum n (fun cs => f (false :: cs)) +
              cutSum n (fun cs => f (true :: cs))

theorem cutSum_add (n : Nat) (f g : List Bool → Nat) :
    cutSum n (fun x => f x+g x) = cutSum n f+cutSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cutSum, ih]
    omega

theorem cutSum_mul (n c : Nat) (f : List Bool → Nat) :
    cutSum n (fun x => c*f x) = c*cutSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cutSum, ih, Nat.mul_add]

theorem cutSum_const (n c : Nat) : cutSum n (fun _ => c) = 2^n*c := by
  induction n with
  | zero => simp [cutSum]
  | succ n ih =>
    simp only [cutSum, ih]
    rw [Nat.pow_succ]
    have e : 2^n*2*c = 2*(2^n*c) := by ac_rfl
    rw [e]
    omega

theorem cutSum_lower (n c : Nat) (f : List Bool → Nat)
    (h : ∀ xs, xs.length = n → c ≤ f xs) :
    2^n*c ≤ cutSum n f := by
  induction n generalizing f with
  | zero => simpa [cutSum] using h [] rfl
  | succ n ih =>
    have a := ih (fun xs => f (false :: xs)) (fun xs hx => h _ (by simp [hx]))
    have b := ih (fun xs => f (true :: xs)) (fun xs hx => h _ (by simp [hx]))
    rw [cutSum,Nat.pow_succ]
    have e : 2^n*2*c = 2*(2^n*c) := by ac_rfl
    rw [e]
    omega

theorem cutSum_mass (bs : List Block) : cutSum bs.length (cutLoad bs) = mass bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, cutSum, cutLoad, cutSum_mul, ih, mass, localMass, Nat.add_mul]

def familyLoad : List (List Block) → List Bool → Nat
  | [], _ => 0
  | b :: bs, cs => cutLoad b cs + familyLoad bs cs

def familyMass : List (List Block) → Nat
  | [] => 0
  | b :: bs => mass b + familyMass bs

theorem family_mass (ts : List (List Block)) (m : Nat)
    (h : ∀ bs ∈ ts, bs.length = m) :
    cutSum m (familyLoad ts) = familyMass ts := by
  induction ts with
  | nil =>
    change cutSum m (fun _ => 0) = 0
    rw [cutSum_const]
    simp
  | cons b ts ih =>
    have hb := cutSum_mass b
    rw [h b (by simp)] at hb
    have ht := ih (fun x hx => h x (by simp [hx]))
    change cutSum m (fun cs => cutLoad b cs + familyLoad ts cs) = _
    rw [cutSum_add,hb,ht]
    rfl

def Ready (B w m : Nat) (bs : List Block) : Prop :=
  bs.length = m ∧ height bs = w ∧ width bs ≤ w ∧ ∀ b ∈ bs, b.h ≤ B

theorem family_bound (ts : List (List Block)) (B w m l : Nat)
    (hB : 0 < B) (hl : B*l ≤ w) (h : ∀ bs ∈ ts, Ready B w m bs) :
    8^l*familyMass ts ≤ ts.length*(5^l*(2^m*4^w)) := by
  induction ts with
  | nil => simp [familyMass]
  | cons b ts ih =>
    obtain ⟨len,hb,wb,sz⟩ := h b (by simp)
    have single := single_bound b B l hB (by simpa [hb] using hl)
      (by simpa [hb] using wb) sz
    rw [len,hb] at single
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [familyMass,List.length_cons,Nat.mul_add,Nat.add_mul]
    omega

/-- One common mixed cut has at most half the target's row dimension
in total port equations. This applies to all terms simultaneously. -/
theorem mixed_cut (ts : List (List Block)) (B w m l : Nat)
    (hB : 0 < B) (hl : B*l ≤ w) (h : ∀ bs ∈ ts, Ready B w m bs)
    (budget : 2*ts.length*5^l ≤ 8^l) :
    ∃ cs : List Bool, cs.length = m ∧ 2*familyLoad ts cs ≤ 4^w := by
  classical
  have hm := family_mass ts m (fun bs hs => (h bs hs).1)
  have scaled := family_bound ts B w m l hB hl h
  rw [← hm] at scaled
  have total : 8^l*(2*cutSum m (familyLoad ts)) ≤ 8^l*(2^m*4^w) := by
    calc
      _ = 2*(8^l*cutSum m (familyLoad ts)) := by ac_rfl
      _ ≤ 2*(ts.length*(5^l*(2^m*4^w))) := Nat.mul_le_mul_left _ scaled
      _ = (2*ts.length*5^l)*(2^m*4^w) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ budget
  have avg : 2*cutSum m (familyLoad ts) ≤ 2^m*4^w := by
    by_cases good : 2*cutSum m (familyLoad ts) ≤ 2^m*4^w
    · exact good
    · have lt := Nat.mul_lt_mul_of_pos_left
        (show 2^m*4^w < 2*cutSum m (familyLoad ts) by omega)
        (powPos 8 l (by decide))
      omega
  by_contra no
  have all (cs : List Bool) (hc : cs.length = m) : 4^w+1 ≤ 2*familyLoad ts cs := by
    by_cases lo : 2*familyLoad ts cs ≤ 4^w
    · exact False.elim (no ⟨cs,hc,lo⟩)
    · omega
  have lb := cutSum_lower m (4^w+1) (fun cs => 2*familyLoad ts cs) all
  rw [cutSum_mul,Nat.mul_add,Nat.mul_one] at lb
  have hp := powPos 2 m (by decide)
  omega

theorem growth (n : Nat) : 2*50^(3+n) ≤ (64:Nat)^(3+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ = (2*50^(3+n))*50 := by rw [Nat.add_succ,Nat.pow_succ]; ac_rfl
      _ ≤ 64^(3+n)*50 := Nat.mul_le_mul_right _ ih
      _ ≤ 64^(3+n)*64 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by rw [Nat.add_succ,Nat.pow_succ]

theorem cofinal_budget (k r : Nat) (hk : 3 ≤ k) (hr : r ≤ 2^k) :
    2*r*5^(2*k) ≤ (8:Nat)^(2*k) := by
  have e : k = 3+(k-3) := by omega
  have hg := growth (k-3)
  rw [← e] at hg
  calc
    _ ≤ 2*2^k*5^(2*k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = 2*50^k := by
      rw [Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow]
      rfl
    _ ≤ 64^k := hg
    _ = _ := by rw [Nat.pow_mul]; rfl

theorem cofinal_mixed_cut (ts : List (List Block)) (B k m : Nat)
    (hB : 0 < B) (hk : 3 ≤ k) (hr : ts.length ≤ 2^k)
    (h : ∀ bs ∈ ts, Ready B (B*(2*k)) m bs) :
    ∃ cs : List Bool, cs.length = m ∧ 2*familyLoad ts cs ≤ 4^(B*(2*k)) :=
  mixed_cut ts B (B*(2*k)) m (2*k) hB (Nat.le_refl _) h (cofinal_budget k ts.length hk hr)

#print axioms pow4_mono
#print axioms local_bound
#print axioms width_bound
#print axioms mass_bound
#print axioms single_bound
#print axioms cutSum_mass
#print axioms family_bound
#print axioms mixed_cut
#print axioms cofinal_budget
#print axioms cofinal_mixed_cut

end CylinderMixed
