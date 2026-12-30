import PrimeOrbRawRank29
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# An exact support condition forces square cardinality

The local supports alone suffice if all internal alphabets have the same
size as the external alphabet. Both adjacent cuts are used simultaneously.
-/

noncomputable section
open Finset
open scoped Classical

namespace PrimeOrb.RawWitness.Square

variable {I : Type} [Fintype I] [DecidableEq I]

private def row (f : I × I → I) (i : I) := univ.image fun j => f (i,j)
private def col (f : I × I → I) (j : I) := univ.image fun i => f (i,j)

private structure Grid (f g : I × I → I) : Prop where
  bij : Function.Bijective fun p => (f p, g p)
  rows : ∀ i j k, ∃ l, f (i,l) = f (i,j) ∧ g (i,l) = g (i,k)
  cols : ∀ i j k, ∃ l, f (l,j) = f (i,j) ∧ g (l,j) = g (k,j)

omit [Fintype I] [DecidableEq I] in
private theorem Grid.swap {f g : I × I → I} (h : Grid f g) : Grid g f := by
  refine ⟨(Equiv.prodComm I I).bijective.comp h.bij, ?_, ?_⟩
  · intro i j k
    obtain ⟨l,hl⟩ := h.rows i k j
    exact ⟨l,hl.symm⟩
  · intro i j k
    obtain ⟨l,hl⟩ := h.cols k j i
    exact ⟨l,hl.symm⟩

private theorem Grid.product {f g : I × I → I} (h : Grid f g) (i : I) :
    (row f i).card * (row g i).card = Fintype.card I := by
  have e : univ.image (fun j => (f (i,j),g (i,j))) = row f i ×ˢ row g i := by
    ext ⟨x,y⟩
    simp only [mem_product,row,mem_image,mem_univ,true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j,hx,hy⟩
      exact ⟨⟨j,hx⟩,⟨j,hy⟩⟩
    · rintro ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩
      exact h.rows i j k
  rw [← card_product, ← e, card_image_of_injOn, card_univ]
  exact fun _ _ _ _ eq => congrArg Prod.snd (h.bij.1 eq)

/-- Count all cells whose first coordinate belongs to a prescribed row.
Within each column, exactly one first-coordinate value can occur. -/
private theorem Grid.count {f g : I × I → I} (h : Grid f g) (i : I) :
    (row f i).card * Fintype.card I = ∑ j, (col g j).card := by
  have key (x j : I) : f (x,j) ∈ row f i ↔ f (x,j) = f (i,j) := by
    constructor
    · intro hm
      obtain ⟨k,_,hk⟩ := mem_image.mp hm
      obtain ⟨l,h₁,h₂⟩ := h.rows i k j
      obtain ⟨m,h₃,h₄⟩ := h.cols x j i
      have e : (i,l) = (m,j) := h.bij.1 (Prod.ext
        (h₁.trans (hk.trans h₃.symm)) (h₂.trans h₄.symm))
      have : i = m := congrArg Prod.fst e
      subst m
      exact h₃.symm
    · intro he
      exact mem_image.mpr ⟨j,mem_univ _,he.symm⟩
  have eq : (univ.filter fun p : I × I => f p = f (i,p.2)).card =
      (row f i ×ˢ (univ : Finset I)).card := by
    apply card_bijective _ h.bij
    rintro ⟨x,j⟩
    simp [key]
  rw [← card_univ, ← card_product, ← eq, card_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have img : (univ.filter fun x => f (x,j) = f (i,j)).image (fun x => g (x,j)) =
      col g j := by
    ext y
    simp only [col,mem_image,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact h.cols i j x
  rw [← img, card_image_of_injOn, card_filter]
  intro x hx y hy eg
  exact congrArg Prod.fst (h.bij.1 (show (f (x,j),g (x,j)) = (f (y,j),g (y,j)) from
    Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eg))

private theorem same_card (f g : I → I)
    (h : ∀ x y, f x = f y ↔ g x = g y) : (univ.image f).card = (univ.image g).card := by
  let z := univ.image fun x => (f x,g x)
  have one : (z.image Prod.fst).card = z.card := by
    apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact Prod.ext e ((h x y).mp e)
  have two : (z.image Prod.snd).card = z.card := by
    apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact Prod.ext ((h x y).mpr e) e
  simpa [z,image_image,Function.comp_def] using one.trans two.symm

/-- Conditions on the four support relations.
Every diagonal occurs and the supports allow no off-diagonal contribution. -/
structure Network (I : Type) where
  A : I → I → I → Prop
  B : I → I → I → Prop
  C : I → I → I → Prop
  D : I → I → I → Prop
  hit : ∀ a b, ∃ i j s t, A a i t ∧ B b i s ∧ C a j s ∧ D b j t
  only : ∀ {a b c d i j s t}, A a i t → B b i s → C c j s → D d j t → a = c ∧ b = d

private structure Routing (W : Network I) where
  a : I × I → I
  b : I × I → I
  s : I × I → I
  t : I × I → I
  ab : Function.Bijective fun p => (a p,b p)
  ts : Function.Bijective fun p => (t p,s p)
  ok : ∀ p, W.A (a p) p.1 (t p) ∧ W.B (b p) p.1 (s p) ∧
    W.C (a p) p.2 (s p) ∧ W.D (b p) p.2 (t p)

variable {W : Network I}

omit [DecidableEq I] in
private theorem routed (W : Network I) : Nonempty (Routing W) := by
  choose i j s t ok using fun p : I × I => W.hit p.1 p.2
  have hij : Function.Injective fun p => (i p,j p) := by
    intro p q h
    obtain ⟨hi,hj⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := W.only (hi ▸ (ok p).1 : W.A p.1 (i q) (t p)) (ok q).2.1
      (ok q).2.2.1 (hj ▸ (ok p).2.2.2 : W.D p.2 (j q) (t p))
    exact Prod.ext ha hb.symm
  have hts : Function.Injective fun p => (t p,s p) := by
    intro p q h
    obtain ⟨ht,hs⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := W.only (ht ▸ (ok p).1 : W.A p.1 (i p) (t q))
      (hs ▸ (ok p).2.1 : W.B p.2 (i p) (s q)) (ok q).2.2.1 (ok q).2.2.2
    exact Prod.ext ha hb
  let e := Equiv.ofBijective _ hij.bijective_of_finite
  refine ⟨⟨fun p => (e.symm p).1, fun p => (e.symm p).2, s ∘ e.symm,
    t ∘ e.symm, e.symm.bijective, hts.bijective_of_finite.comp e.symm.bijective, ?_⟩⟩
  intro p
  obtain ⟨x,rfl⟩ := e.surjective p
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact ok x

variable (R : Routing W)

omit [Fintype I] [DecidableEq I] in
private theorem mix_row (i j k : I) : ∃ l, R.a (i,l) = R.a (i,j) ∧
    R.b (i,l) = R.b (i,k) ∧ R.t (i,l) = R.t (i,j) ∧ R.s (i,l) = R.s (i,k) := by
  obtain ⟨⟨m,n⟩,he⟩ := R.ts.2 (R.t (i,j),R.s (i,k))
  obtain ⟨ht,hs⟩ := Prod.mk.inj he
  have ha : W.A (R.a (i,j)) i (R.t (m,n)) := ht.symm ▸ (R.ok (i,j)).1
  have hb : W.B (R.b (i,k)) i (R.s (m,n)) := hs.symm ▸ (R.ok (i,k)).2.1
  obtain ⟨xa,xb⟩ := W.only ha hb (R.ok (m,n)).2.2.1 (R.ok (m,n)).2.2.2
  obtain ⟨ya,yb⟩ := W.only ha (R.ok (i,n)).2.1 (R.ok (i,n)).2.2.1 (R.ok (m,n)).2.2.2
  have ez : (i,n) = (m,n) := R.ab.1 (Prod.ext (ya.symm.trans xa) yb)
  have : i = m := congrArg Prod.fst ez
  subst m
  exact ⟨n,xa.symm,xb.symm,ht,hs⟩

omit [Fintype I] [DecidableEq I] in
private theorem mix_col (i j k : I) : ∃ l, R.a (l,j) = R.a (i,j) ∧
    R.b (l,j) = R.b (k,j) ∧ R.t (l,j) = R.t (k,j) ∧ R.s (l,j) = R.s (i,j) := by
  obtain ⟨⟨m,n⟩,he⟩ := R.ts.2 (R.t (k,j),R.s (i,j))
  obtain ⟨ht,hs⟩ := Prod.mk.inj he
  have hc : W.C (R.a (i,j)) j (R.s (m,n)) := hs.symm ▸ (R.ok (i,j)).2.2.1
  have hd : W.D (R.b (k,j)) j (R.t (m,n)) := ht.symm ▸ (R.ok (k,j)).2.2.2
  obtain ⟨xa,xb⟩ := W.only (R.ok (m,n)).1 (R.ok (m,n)).2.1 hc hd
  obtain ⟨ya,yb⟩ := W.only (R.ok (m,n)).1 (R.ok (m,j)).2.1 (R.ok (m,j)).2.2.1 hd
  have ez : (m,n) = (m,j) := R.ab.1 (Prod.ext ya (xb.trans yb.symm))
  have : n = j := congrArg Prod.snd ez
  subst n
  exact ⟨m,xa,xb,ht,hs⟩

private theorem square (i : I) : (row R.a i).card * (row R.a i).card = Fintype.card I := by
  have h : Grid R.a R.b := by
    refine ⟨R.ab, ?_, ?_⟩
    · intro x y z
      obtain ⟨l,a,b,_⟩ := mix_row R x y z
      exact ⟨l,a,b⟩
    · intro x y z
      obtain ⟨l,a,b,_⟩ := mix_col R x y z
      exact ⟨l,a,b⟩
  have k : Grid R.t R.s := by
    refine ⟨R.ts, ?_, ?_⟩
    · intro x y z
      obtain ⟨l,_,_,t,s⟩ := mix_row R x y z
      exact ⟨l,t,s⟩
    · intro x y z
      obtain ⟨l,_,_,t,s⟩ := mix_col R z y x
      exact ⟨l,t,s⟩
  have hr : (row R.a i).card = (row R.t i).card := by
    apply same_card
    intro j l
    obtain ⟨m,a,b,t,s⟩ := mix_row R i j l
    constructor
    · intro e
      have eq : (i,m) = (i,l) := R.ab.1 (Prod.ext (a.trans e) b)
      exact t.symm.trans (congrArg R.t eq)
    · intro e
      have eq : (i,m) = (i,l) := R.ts.1 (Prod.ext (t.trans e) s)
      exact a.symm.trans (congrArg R.a eq)
  have hc (j : I) : (col R.s j).card = (col R.a j).card := by
    apply same_card
    intro x y
    obtain ⟨m,a,b,t,s⟩ := mix_col R x j y
    constructor
    · intro e
      have eq : (m,j) = (y,j) := R.ts.1 (Prod.ext t (s.trans e))
      exact a.symm.trans (congrArg R.a eq)
    · intro e
      have eq : (m,j) = (y,j) := R.ab.1 (Prod.ext (a.trans e) b)
      exact s.symm.trans (congrArg R.s eq)
  have hab : (row R.a i).card = (row R.b i).card := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨i⟩)
    rw [hr, k.count, h.swap.count]
    exact sum_congr rfl fun j _ => hc j
  simpa only [← hab] using h.product i

theorem Network.square_card (W : Network I) (i : I) :
    ∃ n : ℕ, n * n = Fintype.card I := by
  obtain ⟨R⟩ := routed W
  exact ⟨_,square R i⟩

/-- Only the off-diagonal summands need to be nonnegative.
The diagonal is allowed arbitrary cancellation as long as it survives. -/
theorem exact_square {K : Type} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (A B C D : I → I → I → K)
    (diag : ∀ a b, (∑ i, ∑ j, ∑ s, ∑ t, A a i t * B b i s * C a j s * D b j t) ≠ 0)
    (off : ∀ a b c d, ¬(a = c ∧ b = d) →
      (∑ i, ∑ j, ∑ s, ∑ t, A a i t * B b i s * C c j s * D d j t) = 0)
    (noCancel : ∀ a b c d, ¬(a = c ∧ b = d) →
      ∀ i j s t, 0 ≤ A a i t * B b i s * C c j s * D d j t) (x : I) :
    ∃ n : ℕ, n * n = Fintype.card I := by
  refine Network.square_card ⟨fun a i t => A a i t ≠ 0, fun b i s => B b i s ≠ 0,
      fun c j s => C c j s ≠ 0, fun d j t => D d j t ≠ 0, ?_, ?_⟩ x
  · intro a b
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (diag a b)
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hj
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i,j,s,t,?_,?_,?_,?_⟩ <;> intro eq <;> simp [eq] at ht
  · intro a b c d i j s t ha hb hc hd
    by_contra ne
    have bound := noCancel a b c d ne
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sum_nonneg (fun j _ => sum_nonneg (fun s _ => sum_nonneg (fun t _ => bound i j s t))))).mp
      (off a b c d ne) i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      sum_nonneg (fun s _ => sum_nonneg (fun t _ => bound i j s t)))).mp hi j (mem_univ j)
    have hp := (sum_eq_zero_iff_of_nonneg (fun s _ =>
      sum_nonneg (fun t _ => bound i j s t))).mp hj s (mem_univ s)
    have ht := (sum_eq_zero_iff_of_nonneg (fun t _ => bound i j s t)).mp hp t (mem_univ t)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd ht

/-- A precise hypothesis for equality in the two cut bounds.
It is weaker than requiring all tables to be entrywise nonnegative. -/
def NoOffCancellation {k : ℕ} (x : Raw k) : Prop :=
  ∀ a b c d, ¬(a = c ∧ b = d) → ∀ i j s t,
    0 ≤ x.t₁ a i t * x.t₂ b i s * x.t₃ c j s * x.t₄ d j t

theorem even_of_tight {k : ℕ} (x : Raw k) (h : ∀ z, read x z = target z)
    (hu : x.u = k) (hv : x.v = k) (hn : NoOffCancellation x) :
    ∃ n, k = n + n := by
  rcases x with ⟨u,v,A,B,C,D⟩
  change u = k at hu
  change v = k at hv
  subst u v
  obtain ⟨r,hr⟩ := exact_square A B C D
    (fun a b => by simpa [read,target] using
      (show read ⟨k,k,A,B,C,D⟩ ((a,b),(a,b)) ≠ 0 by rw [h]; simp [target]))
    (fun a b c d ne => by simpa [read,target,ne] using h ((a,b),(c,d)))
    hn ⟨0,Nat.two_pow_pos _⟩
  rw [show Fintype.card (Label k) = 2 ^ k from Fintype.card_fin _] at hr
  obtain ⟨n,_,rn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show r ∣ 2 ^ k from ⟨r,hr.symm⟩)
  rw [rn, ← pow_add] at hr
  exact ⟨n,(Nat.pow_right_injective (by decide : 1 < 2)) hr.symm⟩

theorem odd_lower {n : ℕ} (x : Raw (2*n+1)) (h : ∀ z, read x z = target z)
    (hn : NoOffCancellation x) : 2 * (2*n+1) + 1 ≤ x.u + x.v := by
  obtain ⟨hu,hv⟩ := exact_widths x h
  by_contra lt
  obtain ⟨m,hm⟩ := even_of_tight x h (by omega) (by omega) hn
  omega

theorem odd_nonnegative {n : ℕ} (x : Raw (2*n+1)) (h : ∀ z, read x z = target z)
    (h₁ : ∀ a i t, 0 ≤ x.t₁ a i t) (h₂ : ∀ b i s, 0 ≤ x.t₂ b i s)
    (h₃ : ∀ c j s, 0 ≤ x.t₃ c j s) (h₄ : ∀ d j t, 0 ≤ x.t₄ d j t) :
    2 * (2*n+1) + 1 ≤ x.u + x.v :=
  odd_lower x h fun a b c d _ i j s t =>
    mul_nonneg (mul_nonneg (mul_nonneg (h₁ a i t) (h₂ b i s)) (h₃ c j s)) (h₄ d j t)

theorem odd_bits {n : ℕ} (x : Raw (2*n+1)) (h : ∀ z, read x z = target z)
    (hb : Bits x) : 2 * (2*n+1) + 1 ≤ x.u + x.v := by
  have ge {r : ℤ} (hr : r = 0 ∨ r = 1) : 0 ≤ r := by omega
  exact odd_nonnegative x h (fun a i t => ge (hb.1 a i t)) (fun b i s => ge (hb.2.1 b i s))
    (fun c j s => ge (hb.2.2.1 c j s)) (fun d j t => ge (hb.2.2.2 d j t))

end PrimeOrb.RawWitness.Square
end

#print axioms PrimeOrb.RawWitness.Square.Network.square_card
#print axioms PrimeOrb.RawWitness.Square.exact_square
#print axioms PrimeOrb.RawWitness.Square.even_of_tight
#print axioms PrimeOrb.RawWitness.Square.odd_nonnegative
#print axioms PrimeOrb.RawWitness.Square.odd_bits
