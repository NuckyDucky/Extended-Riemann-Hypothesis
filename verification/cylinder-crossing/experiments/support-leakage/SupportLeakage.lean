import Lean

/-! Two cut-support injections and the local nonnegative leakage inequality.
No tensor, price, or Mathlib imports. -/
namespace CylinderSupport

def Loop {L U V : Type} (A B C D : L → U → V → Prop)
    (a b c d : L) : Prop :=
  ∃ i j : U, ∃ x y : V,
    A a i y ∧ B b i x ∧ C c j x ∧ D d j y

def Clean {L U V : Type} (A B C D : L → U → V → Prop) : Prop :=
  ∀ a b c d, Loop A B C D a b c d → a = c ∧ b = d

theorem right_unique {L U V : Type} {A B C D : L → U → V → Prop}
    (clean : Clean A B C D) {a b c d : L} {i j i' j' : U} {x y : V}
    (h : A a i y ∧ B b i x ∧ C a j x ∧ D b j y)
    (h' : A c i' y ∧ B d i' x ∧ C c j' x ∧ D d j' y) :
    a = c ∧ b = d :=
  clean a b c d ⟨i,j',x,y,h.1,h.2.1,h'.2.2.1,h'.2.2.2⟩

theorem left_unique {L U V : Type} {A B C D : L → U → V → Prop}
    (clean : Clean A B C D) {a b c d : L} {i j : U} {x y x' y' : V}
    (h : A a i y ∧ B b i x ∧ C a j x ∧ D b j y)
    (h' : A c i y' ∧ B d i x' ∧ C c j x' ∧ D d j y') :
    a = c ∧ b = d := by
  obtain ⟨hac,hdb⟩ := clean a d c b ⟨i,j,x',y,h.1,h'.2.1,h'.2.2.1,h.2.2.2⟩
  exact ⟨hac,hdb.symm⟩

abbrev Diag {L U V : Type} (A B C D : L → U → V → Prop) :=
  {p : L × L // Loop A B C D p.1 p.2 p.1 p.2}

theorem right_injection {L U V : Type} {A B C D : L → U → V → Prop}
    (clean : Clean A B C D) :
    ∃ f : Diag A B C D → V × V, ∀ p q, f p = f q → p = q := by
  classical
  have ex (p : Diag A B C D) : ∃ k : V × V, ∃ i j : U,
      A p.val.1 i k.2 ∧ B p.val.2 i k.1 ∧ C p.val.1 j k.1 ∧ D p.val.2 j k.2 := by
    obtain ⟨i,j,x,y,h⟩ := p.property
    exact ⟨(x,y),i,j,h⟩
  let f (p : Diag A B C D) := Classical.choose (ex p)
  refine ⟨f,?_⟩
  intro p q eq
  obtain ⟨i,j,h⟩ := Classical.choose_spec (ex p)
  obtain ⟨i',j',h'⟩ := Classical.choose_spec (ex q)
  change f p = f q at eq
  change A p.val.1 i (f p).2 ∧ B p.val.2 i (f p).1 ∧ C p.val.1 j (f p).1 ∧ D p.val.2 j (f p).2 at h
  change A q.val.1 i' (f q).2 ∧ B q.val.2 i' (f q).1 ∧ C q.val.1 j' (f q).1 ∧ D q.val.2 j' (f q).2 at h'
  rw [← eq] at h'
  obtain ⟨ha,hb⟩ := right_unique clean h h'
  exact Subtype.ext (Prod.ext ha hb)

theorem left_injection {L U V : Type} {A B C D : L → U → V → Prop}
    (clean : Clean A B C D) :
    ∃ f : Diag A B C D → U × U, ∀ p q, f p = f q → p = q := by
  classical
  have ex (p : Diag A B C D) : ∃ k : U × U, ∃ x y : V,
      A p.val.1 k.1 y ∧ B p.val.2 k.1 x ∧ C p.val.1 k.2 x ∧ D p.val.2 k.2 y := by
    obtain ⟨i,j,x,y,h⟩ := p.property
    exact ⟨(i,j),x,y,h⟩
  let f (p : Diag A B C D) := Classical.choose (ex p)
  refine ⟨f,?_⟩
  intro p q eq
  obtain ⟨x,y,h⟩ := Classical.choose_spec (ex p)
  obtain ⟨x',y',h'⟩ := Classical.choose_spec (ex q)
  change f p = f q at eq
  change A p.val.1 (f p).1 y ∧ B p.val.2 (f p).1 x ∧ C p.val.1 (f p).2 x ∧ D p.val.2 (f p).2 y at h
  change A q.val.1 (f q).1 y' ∧ B q.val.2 (f q).1 x' ∧ C q.val.1 (f q).2 x' ∧ D q.val.2 (f q).2 y' at h'
  rw [← eq] at h'
  obtain ⟨ha,hb⟩ := left_unique clean h h'
  exact Subtype.ext (Prod.ext ha hb)

/-- A clean anchored rectangle carries the two independent halves of b. -/
def Anchored {A H I : Type} (a₀ : A) (h₀ : H)
    (a : A) (b : H × I × I) (c : A) (d : H × I × I) : Prop :=
  ∃ i j x y : I, a = a₀ ∧ i = y ∧ b.1 = h₀ ∧ b.2.1 = i ∧ b.2.2 = x ∧
    c = a₀ ∧ j = x ∧ d.1 = h₀ ∧ d.2.1 = y ∧ d.2.2 = j

theorem anchored_exact {A H I : Type} (a₀ : A) (h₀ : H)
    (a : A) (b : H × I × I) (c : A) (d : H × I × I) :
    Anchored a₀ h₀ a b c d ↔ a = a₀ ∧ c = a₀ ∧ b.1 = h₀ ∧ b = d := by
  constructor
  · rintro ⟨i,j,x,y,ha,hi,hb,hbi,hbx,hc,hj,hd,hdy,hdj⟩
    exact ⟨ha,hc,hb,Prod.ext (hb.trans hd.symm)
      (Prod.ext (hbi.trans (hi.trans hdy.symm)) (hbx.trans (hj.symm.trans hdj.symm)))⟩
  · rintro ⟨ha,hc,hb,hbd⟩
    subst d
    exact ⟨b.2.1,b.2.2,b.2.2,b.2.1,ha,rfl,hb,rfl,rfl,hc,rfl,hb,rfl,rfl⟩

/-- Elementary integer AM-GM, in the form used for rectangle leakage. -/
theorem twice_le_sum (x y t : Nat) (h : t*t ≤ x*y) : 2*t ≤ x+y := by
  have impossible (a b : Nat) (ha : a < t) (hs : a+b < 2*t)
      (hp : t*t ≤ a*b) : False := by
    let k := t-a
    have hk : 0 < k := by omega
    have ht : t = a+k := by omega
    have hb : b ≤ t+k := by omega
    have hm := Nat.mul_le_mul_left a hb
    have he : a*(t+k) + k*k = t*t := by
      rw [ht]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm k a]
      omega
    have hpos : 0 < k*k := Nat.mul_pos hk hk
    omega
  by_cases hs : 2*t ≤ x+y
  · exact hs
  · exfalso
    have hlt : x+y < 2*t := by omega
    by_cases hx : x < t
    · exact impossible x y hx hlt h
    · have hy : y < t := by omega
      exact impossible y x hy (by omega) (by simpa only [Nat.mul_comm y x] using h)

/-- Two off-diagonal entries pay twice the smaller diagonal entry. -/
theorem rectangle_leak (a b c d : Nat) (h : a*b ≤ c*d) :
    2*(a*b) ≤ a*d + c*b := by
  apply twice_le_sum (a*d) (c*b) (a*b)
  calc
    (a*b)*(a*b) ≤ (a*b)*(c*d) := Nat.mul_le_mul_left (a*b) h
    _ = (a*d)*(c*b) := by ac_rfl

/-- Finite pigeonhole without a Mathlib dependency. -/
theorem count_injection (n m : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < m → f i < n)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction n generalizing m f with
  | zero =>
    by_cases hm : m = 0
    · omega
    · have h := bound 0 (by omega)
      omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      let a := f m
      have ha : a < n+1 := bound m (by omega)
      have neq (i : Nat) (hi : i < m) : f i ≠ a := by
        intro he
        have e := inj i m (by omega) (by omega) he
        omega
      let g (i : Nat) := if f i < a then f i else f i-1
      have gb (i : Nat) (hi : i < m) : g i < n := by
        have h := bound i (by omega)
        have hn := neq i hi
        by_cases hh : f i < a <;> simp [g,hh] <;> omega
      have gi (i j : Nat) (hi : i < m) (hj : j < m) (eq : g i = g j) : i = j := by
        have ni := neq i hi
        have nj := neq j hj
        have e : f i = f j := by
          by_cases h1 : f i < a <;> by_cases h2 : f j < a <;>
            simp [g,h1,h2] at eq <;> omega
        exact inj i j (by omega) (by omega) e
      have h := ih m g gb gi
      omega

theorem blocks_unique (a b x y c : Nat) (hx : x < c) (hy : y < c)
    (eq : a*c+x = b*c+y) : a = b ∧ x = y := by
  have no (i j s t : Nat) (hi : i < j) (hs : s < c) : i*c+s < j*c+t := by
    have h := Nat.mul_le_mul_right c (show i+1 ≤ j by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  have e : a = b := by
    by_cases h : a < b
    · have hh := no a b x y h hx
      omega
    · by_cases k : b < a
      · have hh := no b a y x k hy
        omega
      · omega
  subst b
  exact ⟨rfl,by omega⟩

/-- A cover by r supports, each admitting an injection into cap slots. -/
theorem cover_count (n r cap : Nat) (S : Nat → Nat → Prop) (code : Nat → Nat → Nat)
    (cover : ∀ p, p < n → ∃ j, j < r ∧ S j p)
    (bounded : ∀ j p, j < r → p < n → S j p → code j p < cap)
    (inj : ∀ j p q, j < r → p < n → q < n → S j p → S j q → code j p = code j q → p = q) :
    n ≤ r*cap := by
  classical
  let chosen (p : Nat) := if hp : p < n then Classical.choose (cover p hp) else 0
  have picked (p : Nat) (hp : p < n) : chosen p < r ∧ S (chosen p) p := by
    simpa only [chosen,dite_eq_left hp] using Classical.choose_spec (cover p hp)
  let f (p : Nat) := chosen p*cap + code (chosen p) p
  apply count_injection (r*cap) n f
  · intro p hp
    have hu := picked p hp
    have hc := bounded (chosen p) p hu.1 hp hu.2
    have h := Nat.mul_le_mul_right cap (show chosen p+1 ≤ r by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    change chosen p*cap + code (chosen p) p < r*cap
    omega
  · intro p q hp hq eq
    have up := picked p hp
    have uq := picked q hq
    have cp := bounded (chosen p) p up.1 hp up.2
    have cq := bounded (chosen q) q uq.1 hq uq.2
    obtain ⟨h,j⟩ := blocks_unique _ _ _ _ cap cp cq eq
    rw [← h] at uq j
    exact inj (chosen p) p q up.1 hp hq up.2 uq.2 j

#print axioms right_unique
#print axioms left_unique
#print axioms right_injection
#print axioms left_injection
#print axioms anchored_exact
#print axioms twice_le_sum
#print axioms rectangle_leak
#print axioms count_injection
#print axioms blocks_unique
#print axioms cover_count
end CylinderSupport
