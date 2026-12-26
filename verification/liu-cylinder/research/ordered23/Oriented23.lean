import TurnContent
/-! Nick's signed third-factor readout, before squaring. A single ordering
of the roots supplies the whole family of power readings. -/
namespace Plane23.Signed
open PF
open scoped Quaternion

variable {R : Type*} [CommRing R] {x y z : R}

def cyc (x y z : R) (b : Bool) :=
  (frame x y z * (if b then frame y z x else frame z x y) * normal R).re

def sign9 (R : Type*) [CommRing R] (b : Bool) : R := if b then 9 else -9

theorem cyclic (h : Triple x y z) (b : Bool) : cyc x y z b = sign9 R b := by
  cases b
  · exact (directions h).2.2.1
  · exact (directions h).2.2.2

theorem sign_injective (h : (18:R) ≠ 0) : Function.Injective (sign9 R) := by
  intro a b e
  cases a <;> cases b <;> first | rfl | (exfalso; apply h; simp only [sign9, Bool.false_eq_true,ite_false,ite_true] at e; first | linear_combination e | linear_combination -e)

theorem cyclic_separation (h : Triple x y z) (ne : (18:R) ≠ 0) :
    cyc x y z true ^ 2 = cyc x y z false ^ 2 ∧
      cyc x y z true ≠ cyc x y z false := by
  simp only [cyclic h]
  exact ⟨by simp [sign9],fun e => (by decide : true ≠ false) (sign_injective ne e)⟩

def reading (x y z : R) (n : ℕ) :=
  (frame x y z * frame (x^n) (y^n) (z^n) * normal R).re

theorem shared (h : Triple x y z) (n : ℕ) :
    reading x y z n = reading x y z 2 * (coeff n:R) := by
  unfold reading
  rw [(remembers _ _ _ _ _ _).2.1,(remembers _ _ _ _ _ _).2.1,
    ordered_power h,ordered_power h,show coeff 2 = 1 from rfl]
  push_cast
  ring

theorem reverse (h : Triple x y z) (n : ℕ) :
    reading y x z n = -reading x y z n := by
  have k : Triple y x z := by
    constructor
    · linear_combination h.sum
    · linear_combination h.pairs
    · linear_combination h.prod
  unfold reading
  rw [(remembers _ _ _ _ _ _).2.1,(remembers _ _ _ _ _ _).2.1,
    ordered_power k,ordered_power h]
  ring

theorem only_two [IsDomain R] {a b c : R} (h : Triple x y z) (g : Triple a b c) :
    (∀ n, reading a b c n = reading x y z n) ∨
    (∀ n, reading a b c n = -reading x y z n) := by
  have e : reading a b c 2 ^ 2 = reading x y z 2 ^ 2 :=
    (Patch23.read_square g 2).trans (Patch23.read_square h 2).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with same|neg
  · exact Or.inl fun n => by rw [shared g n,shared h n,same]
  · exact Or.inr fun n => by rw [shared g n,shared h n,neg,neg_mul]

theorem size_two [IsDomain R] {L : Type*} (a b c : L → R)
    (h : ∀ j, Triple (a j) (b j) (c j)) :
    Nat.card (Set.range fun j => reading (a j) (b j) (c j)) ≤ 2 := by
  classical
  cases isEmpty_or_nonempty L with
  | inl _ => rw [Set.range_eq_empty]; simp
  | inr p =>
    let r := reading (a p.some) (b p.some) (c p.some)
    have sub : Set.range (fun j => reading (a j) (b j) (c j)) ⊆
        (↑({r,-r} : Finset (ℕ → R)) : Set (ℕ → R)) := by
      rintro _ ⟨j,rfl⟩
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
      exact (only_two (h p.some) (h j)).imp funext funext
    exact (Nat.card_mono (Finset.finite_toSet _) sub).trans (by
      rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]; exact Finset.card_le_two)

#print axioms cyclic_separation
#print axioms shared
#print axioms reverse
#print axioms only_two
#print axioms size_two
end Plane23.Signed
