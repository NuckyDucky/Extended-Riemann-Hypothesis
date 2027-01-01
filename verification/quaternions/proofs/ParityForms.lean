import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PaintLaws.ParityForms

def Q0 (u v : ℤ) := u^2 + u*v + 6*v^2
def Q1 (u v : ℤ) := 2*u^2 + u*v + 3*v^2
def A (x y : ℤ) := x^2 + 23*y^2
def B (x y : ℤ) := 3*x^2 + 2*x*y + 8*y^2

abbrev Rep (F : ℤ → ℤ → ℤ) (n : ℤ) := {p : ℤ × ℤ // F p.1 p.2 = n}
noncomputable def count (F : ℤ → ℤ → ℤ) (n : ℤ) := Nat.card (Rep F n)

theorem transformA (x y : ℤ) : Q0 (x-y) (2*y) = A x y := by
  unfold A Q0
  ring

theorem transformB (x y : ℤ) : Q1 (2*y) x = B x y := by
  unfold B Q1
  ring

private theorem parity (u : ℤ) : ∃ k : ℤ, u = 2*k ∨ u = 2*k+1 := by
  exact ⟨u/2, by omega⟩

theorem Q0_even {u v : ℤ} (h : Odd (Q0 u v)) : 2*(v/2) = v := by
  obtain ⟨k, hk⟩ := h
  unfold Q0 at hk
  obtain ⟨a, rfl | rfl⟩ := parity u <;>
    obtain ⟨b, rfl | rfl⟩ := parity v <;> ring_nf at hk <;> omega

theorem Q1_even {u v : ℤ} (h : Odd (Q1 u v)) : 2*(u/2) = u := by
  obtain ⟨k, hk⟩ := h
  unfold Q1 at hk
  obtain ⟨a, rfl | rfl⟩ := parity u <;>
    obtain ⟨b, rfl | rfl⟩ := parity v <;> ring_nf at hk <;> omega

def equivA {n : ℤ} (hn : Odd n) : Rep A n ≃ Rep Q0 n where
  toFun p := ⟨(p.val.1-p.val.2, 2*p.val.2), (transformA _ _).trans p.property⟩
  invFun p := ⟨(p.val.1+p.val.2/2, p.val.2/2), by
    dsimp
    rw [← transformA, add_sub_cancel_right, Q0_even (p.property.symm ▸ hn : Odd (Q0 p.val.1 p.val.2))]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have h := Q0_even (p.property.symm ▸ hn : Odd (Q0 p.val.1 p.val.2))
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

def equivB {n : ℤ} (hn : Odd n) : Rep B n ≃ Rep Q1 n where
  toFun p := ⟨(2*p.val.2, p.val.1), (transformB _ _).trans p.property⟩
  invFun p := ⟨(p.val.2, p.val.1/2), by
    dsimp
    rw [← transformB, Q1_even (p.property.symm ▸ hn : Odd (Q1 p.val.1 p.val.2))]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp; omega
  right_inv p := by
    have h := Q1_even (p.property.symm ▸ hn : Odd (Q1 p.val.1 p.val.2))
    apply Subtype.ext
    apply Prod.ext <;> dsimp; omega

theorem countA {n : ℤ} (hn : Odd n) : count A n = count Q0 n :=
  Nat.card_congr (equivA hn)

theorem countB {n : ℤ} (hn : Odd n) : count B n = count Q1 n :=
  Nat.card_congr (equivB hn)

private theorem finiteRep (F : ℤ → ℤ → ℤ) (n : ℤ)
    (h : ∀ x y, x^2 + y^2 ≤ 2*F x y) : Finite (Rep F n) := by
  let I := Set.Icc (-(2*n+1)) (2*n+1)
  have bounds (p : Rep F n) : p.val.1 ∈ I ∧ p.val.2 ∈ I := by
    have b := h p.val.1 p.val.2
    rw [p.property] at b
    simp only [I, Set.mem_Icc]
    have lin (z : ℤ) : -z ≤ z^2 + 1 ∧ z ≤ z^2 + 1 := by
      constructor <;> nlinarith [sq_nonneg (z+1), sq_nonneg (z-1)]
    have h₁ := lin p.val.1
    have h₂ := lin p.val.2
    have hx := sq_nonneg p.val.1
    have hy := sq_nonneg p.val.2
    omega
  let f : Rep F n → I × I := fun p =>
    (⟨p.val.1, (bounds p).1⟩, ⟨p.val.2, (bounds p).2⟩)
  exact Finite.of_injective f fun a b e => Subtype.ext (Prod.ext
    (congrArg (fun q : I × I => q.1.val) e) (congrArg (fun q : I × I => q.2.val) e))

theorem finiteQ0 (n : ℤ) : Finite (Rep Q0 n) := by
  apply finiteRep
  intro x y
  unfold Q0
  nlinarith [sq_nonneg (x+y)]

theorem finiteQ1 (n : ℤ) : Finite (Rep Q1 n) := by
  apply finiteRep
  intro x y
  unfold Q1
  nlinarith [sq_nonneg (x+y)]

theorem finiteA (n : ℤ) : Finite (Rep A n) := by
  apply finiteRep
  intro x y
  unfold A
  nlinarith

theorem finiteB (n : ℤ) : Finite (Rep B n) := by
  apply finiteRep
  intro x y
  unfold B
  nlinarith [sq_nonneg (x+y)]

/-! The determinant-three maps. A3 and B3 are the forms called A and B
in Residues.py. The earlier A and B correspond to C and D there. -/

def H (x y : ℤ) := x^2 + x*y + 52*y^2
def G (x y : ℤ) := 4*x^2 + x*y + 13*y^2
def A3 (x y : ℤ) := 8*x^2 + 7*x*y + 8*y^2
def B3 (x y : ℤ) := 2*x^2 + x*y + 26*y^2

private theorem thirds (u : ℤ) : ∃ k : ℤ, u = 3*k ∨ u = 3*k+1 ∨ u = 3*k+2 :=
  ⟨u/3, by omega⟩

private theorem liftRep {F Q : ℤ → ℤ → ℤ} {n : ℤ}
    (f g : ℤ → ℤ → ℤ × ℤ)
    (map : ∀ x y, Q (f x y).1 (f x y).2 = F x y)
    (left : ∀ x y, g (f x y).1 (f x y).2 = (x,y))
    (right : ∀ u v, Q u v = n → f (g u v).1 (g u v).2 = (u,v)) :
    Nonempty (Rep F n ≃ Rep Q n) := by
  refine ⟨{
    toFun := fun p => ⟨f p.val.1 p.val.2, (map _ _).trans p.property⟩
    invFun := fun p => ⟨g p.val.1 p.val.2, ?_⟩
    left_inv := fun p => Subtype.ext (left _ _)
    right_inv := fun p => Subtype.ext (right _ _ p.property)
  }⟩
  rw [← map, right _ _ p.property]
  exact p.property

private theorem count_zero {F : ℤ → ℤ → ℤ} {n : ℤ} (h : ∀ x y, F x y ≠ n) :
    count F n = 0 := by
  let _ : IsEmpty (Rep F n) := ⟨fun p => h _ _ p.property⟩
  exact Nat.card_of_isEmpty

theorem transformH (x y : ℤ) : Q0 (x-y) (3*y) = H x y := by
  unfold H Q0
  ring

theorem countH {n : ℤ} (hn : n % 3 = 1) : count H n = count Q0 n := by
  have restrict (u v : ℤ) (h : Q0 u v = n) : v % 3 = 0 := by
    unfold Q0 at h
    obtain ⟨a, rfl | rfl | rfl⟩ := thirds u <;>
      obtain ⟨b, rfl | rfl | rfl⟩ := thirds v <;> ring_nf at h <;> omega
  have e : Nonempty (Rep H n ≃ Rep Q0 n) := by
    refine liftRep (fun x y => (x-y, 3*y)) (fun u v => (u+v/3, v/3))
      transformH ?_ ?_
    · intro x y
      apply Prod.ext <;> dsimp <;> omega
    · intro u v h
      have := restrict u v h
      apply Prod.ext <;> dsimp <;> omega
  exact Nat.card_congr e.some

theorem countH_zero {n : ℤ} (hn : n % 3 = 2) : count H n = 0 := by
  apply count_zero
  intro x y h
  unfold H at h
  obtain ⟨a, rfl | rfl | rfl⟩ := thirds x <;>
    obtain ⟨b, rfl | rfl | rfl⟩ := thirds y <;> ring_nf at h <;> omega

theorem finiteH (n : ℤ) : Finite (Rep H n) := by
  apply finiteRep
  intro x y
  unfold H
  nlinarith [sq_nonneg (x+y)]

#print axioms countH
#print axioms countH_zero
#print axioms finiteH

theorem transformG (x y : ℤ) : Q1 (x+2*y) (-x+y) = G x y := by
  unfold G Q1
  ring

theorem countG {n : ℤ} (hn : n % 3 = 1) : count G n = count Q1 n := by
  have restrict (u v : ℤ) (h : Q1 u v = n) : (u+v) % 3 = 0 := by
    unfold Q1 at h
    obtain ⟨a, rfl | rfl | rfl⟩ := thirds u <;>
      obtain ⟨b, rfl | rfl | rfl⟩ := thirds v <;> ring_nf at h <;> omega
  have e : Nonempty (Rep G n ≃ Rep Q1 n) := by
    refine liftRep (fun x y => (x+2*y, -x+y)) (fun u v => ((u+v)/3-v, (u+v)/3))
      transformG ?_ ?_
    · intro x y
      apply Prod.ext <;> dsimp <;> omega
    · intro u v h
      have := restrict u v h
      apply Prod.ext <;> dsimp <;> omega
  exact Nat.card_congr e.some

theorem countG_zero {n : ℤ} (hn : n % 3 = 2) : count G n = 0 := by
  apply count_zero
  intro x y h
  unfold G at h
  obtain ⟨a, rfl | rfl | rfl⟩ := thirds x <;>
    obtain ⟨b, rfl | rfl | rfl⟩ := thirds y <;> ring_nf at h <;> omega

theorem finiteG (n : ℤ) : Finite (Rep G n) := by
  apply finiteRep
  intro x y
  unfold G
  nlinarith [sq_nonneg (x+y)]

#print axioms countG
#print axioms countG_zero
#print axioms finiteG

theorem transformA3 (x y : ℤ) : Q0 (x-2*y) (x+y) = A3 x y := by
  unfold A3 Q0
  ring

theorem countA3 {n : ℤ} (hn : n % 3 = 2) : count A3 n = count Q0 n := by
  have restrict (u v : ℤ) (h : Q0 u v = n) : (v-u) % 3 = 0 := by
    unfold Q0 at h
    obtain ⟨a, rfl | rfl | rfl⟩ := thirds u <;>
      obtain ⟨b, rfl | rfl | rfl⟩ := thirds v <;> ring_nf at h <;> omega
  have e : Nonempty (Rep A3 n ≃ Rep Q0 n) := by
    refine liftRep (fun x y => (x-2*y, x+y)) (fun u v => (v-(v-u)/3, (v-u)/3))
      transformA3 ?_ ?_
    · intro x y
      apply Prod.ext <;> dsimp <;> omega
    · intro u v h
      have := restrict u v h
      apply Prod.ext <;> dsimp <;> omega
  exact Nat.card_congr e.some

theorem countA3_zero {n : ℤ} (hn : n % 3 = 1) : count A3 n = 0 := by
  apply count_zero
  intro x y h
  unfold A3 at h
  obtain ⟨a, rfl | rfl | rfl⟩ := thirds x <;>
    obtain ⟨b, rfl | rfl | rfl⟩ := thirds y <;> ring_nf at h <;> omega

theorem finiteA3 (n : ℤ) : Finite (Rep A3 n) := by
  apply finiteRep
  intro x y
  unfold A3
  nlinarith [sq_nonneg (x+y)]

#print axioms countA3
#print axioms countA3_zero
#print axioms finiteA3

theorem transformB3 (x y : ℤ) : Q1 (x+y) (-3*y) = B3 x y := by
  unfold B3 Q1
  ring

theorem countB3 {n : ℤ} (hn : n % 3 = 2) : count B3 n = count Q1 n := by
  have restrict (u v : ℤ) (h : Q1 u v = n) : v % 3 = 0 := by
    unfold Q1 at h
    obtain ⟨a, rfl | rfl | rfl⟩ := thirds u <;>
      obtain ⟨b, rfl | rfl | rfl⟩ := thirds v <;> ring_nf at h <;> omega
  have e : Nonempty (Rep B3 n ≃ Rep Q1 n) := by
    refine liftRep (fun x y => (x+y, -3*y)) (fun u v => (u+v/3, -(v/3)))
      transformB3 ?_ ?_
    · intro x y
      apply Prod.ext <;> dsimp <;> omega
    · intro u v h
      have := restrict u v h
      apply Prod.ext <;> dsimp <;> omega
  exact Nat.card_congr e.some

theorem countB3_zero {n : ℤ} (hn : n % 3 = 1) : count B3 n = 0 := by
  apply count_zero
  intro x y h
  unfold B3 at h
  obtain ⟨a, rfl | rfl | rfl⟩ := thirds x <;>
    obtain ⟨b, rfl | rfl | rfl⟩ := thirds y <;> ring_nf at h <;> omega

theorem finiteB3 (n : ℤ) : Finite (Rep B3 n) := by
  apply finiteRep
  intro x y
  unfold B3
  nlinarith [sq_nonneg (x+y)]

#print axioms countB3
#print axioms countB3_zero
#print axioms finiteB3


#print axioms countA
#print axioms countB
#print axioms finiteQ0
#print axioms finiteQ1
#print axioms finiteA
#print axioms finiteB
end PaintLaws.ParityForms
