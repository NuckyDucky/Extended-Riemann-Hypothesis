import OrbSigns
import OrbPrior

/-!
## The two signed reports in the Prime Orb

We use the actual cyclic displays. In the second display the addressing
changes before we form the pulse. One reading suffices for a price gap.
-/
noncomputable section
namespace OrbArithmetic.Signed
open OrbDelay OrbDelay.SignCount
open Real
open scoped Classical

variable {d r n : ℕ}
abbrev Block (d : ℕ) := Ix d → Bits

def one (x : Block d) := Cyclic.display d true (lift x)
def two (x : Block d) :=
  (one x, Cyclic.display d true (Shear.readdress d (lift x)))

lemma agree (x y : Block d) : one x = one y ↔ obs true x = obs true y := by
  rw [one,one,Cyclic.equal_iff]
  exact ⟨fun h => funext fun i => h i i.isLt,fun h j hj => congrFun h ⟨j,hj⟩⟩

theorem two_injective (d : ℕ) : Function.Injective (two (d := d)) := by
  intro x y h
  have t := Cyclic.recover d (lift x) (lift y) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have inj : Function.Injective triple := by
    unfold Function.Injective
    decide +kernel
  funext i
  obtain ⟨s,hs⟩ := i
  apply inj
  simpa only [lift,dite_eq_left hs] using t s hs

/-- A single read may forget at most one bit in each triple. -/
theorem single {x : Fin (3^(d+1)) → F} :
    Nat.card {b : Block d // one b = x} ≤ 2^(3^d) := by
  by_cases h : ∃ b : Block d, one b = x
  · obtain ⟨b,rfl⟩ := h
    let f : {y : Block d // one y = one b} → SignCount.Fiber true b :=
      fun y => ⟨y.val,(agree b y.val).mp y.property.symm⟩
    have hi : Function.Injective f := by
      intro u v h
      have eq := congrArg Subtype.val h
      exact Subtype.ext eq
    refine (Nat.card_le_card_of_injective f hi).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact maxFiber true b
  · have emp : IsEmpty {b : Block d // one b = x} :=
      ⟨fun v => h ⟨v.val,v.property⟩⟩
    simp

/-- Any fixed block coding of the binary suffix works. -/
abbrev Packing (d r : ℕ) := ZMod (2^r) ≃
  (Fin (r / 3^(d+1)) → Block d) × Fin (2^(r % 3^(d+1)))

def pack (d r : ℕ) : Packing d r := by
  apply Fintype.equivOfCardEq
  rw [ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    SignCount.inputCount,Fintype.card_fin]
  rw [show 8 = (2:ℕ)^3 by decide, ← pow_mul,← pow_mul,← pow_add,
    ← mul_assoc, ← pow_succ', Nat.div_add_mod]

def report (e : Packing d r) (w : Fin n → ZMod (2^r)) (i : Fin n)
    (j : Fin (r / 3^(d+1))) := one ((e (w i)).1 j)

/-- Include the unpaired remainder when recovering a full word. -/
def paired (e : Packing d r) (w : Fin n → ZMod (2^r)) (i : Fin n) :=
  (fun j => two ((e (w i)).1 j), (e (w i)).2)

theorem paired_injective (e : Packing d r) : Function.Injective (paired (n := n) e) := by
  intro v w h
  funext i
  apply e.injective
  have ht := congrArg Prod.snd (congrFun h i)
  refine Prod.ext (funext fun j => two_injective d
    (congrFun (congrArg Prod.fst (congrFun h i)) j)) ht

theorem ambiguity (e : Packing d r)
    (x : Fin n → Fin (r / 3^(d+1)) → Fin (3^(d+1)) → F) :
    Nat.card {w : Fin n → ZMod (2^r) // report e w = x} ≤
      2^((3^d*(r / 3^(d+1)) + r % 3^(d+1))*n) := by
  have embed (t : Fin (3^(d+1)) → F) :
      Nonempty ({b : Block d // one b = t} ↪ Fin (2^(3^d))) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using (single (d := d) (x := t))
  let b (t : Fin (3^(d+1)) → F) := Classical.choice (embed t)
  let f : {w : Fin n → ZMod (2^r) // report e w = x} →
      (Fin n → (Fin (r / 3^(d+1)) → Fin (2^(3^d))) × Fin (2^(r % 3^(d+1)))) :=
    fun w i => (fun j => b (x i j) ⟨(e (w.val i)).1 j,congrFun (congrFun w.property i) j⟩,
      (e (w.val i)).2)
  have inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext i
    apply e.injective
    have ht := congrArg Prod.snd (congrFun h i)
    refine Prod.ext ?_ ht
    funext j
    have eq := congrFun (congrArg Prod.fst (congrFun h i)) j
    exact congrArg Subtype.val ((b (x i j)).injective eq)
  have h := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,← pow_mul,← pow_add] using h

#print axioms two_injective
#print axioms ambiguity
#print axioms paired_injective
end OrbArithmetic.Signed
